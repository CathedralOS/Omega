//! A catalog identity must arrive through real bundled source and retain its
//! complete generic header. These controls do not claim application checking.

use language_core::sealed_intrinsics::{CollectionPrimitive, CompilerPrimitive};
use std::sync::Arc;

const INDEXING: &str = include_str!(concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/../../../../../../../source/library/core/collections/indexing.omg"
));

fn typed(
    text: &str,
    origin: source_admission::SourceOrigin,
) -> Result<crate::source_state::TypedTrees, Vec<diagnostics::Diagnostic>> {
    typed_at(text, "collections/indexing.omg", origin)
}

fn typed_at(
    text: &str,
    path: &str,
    origin: source_admission::SourceOrigin,
) -> Result<crate::source_state::TypedTrees, Vec<diagnostics::Diagnostic>> {
    let mut sources = crate::source_inputs::SourceMap::default();
    let source = sources
        .add_checked_instance(
            format!("toolchain/{path}").into(),
            text.to_owned(),
            "toolchain".into(),
            None,
            origin,
            source_admission::SourceResolutionStratum::Base,
            source_provenance::DependencyScope::Product,
        )
        .source_id;
    let tokens = crate::frontend_fixture::Lexer::new(text)
        .tokenize()
        .expect("catalog source tokenizes");
    let syntax = crate::frontend_fixture::parse_syntax_trees_with_id(source, &tokens)
        .expect("catalog source parses");
    let resolved =
        crate::resolution::test_support::resolve_complete(crate::resolution::ResolutionRequest {
            syntax,
            sources: Some(Arc::new(sources)),
            top_level_bindings: vec![],
            retained_base: None,
        })?;
    crate::typing::lower_symbol_resolved_trees(&resolved).map_err(|error| vec![error])
}

fn run_partition_trees(product: &str) -> crate::source_state::TypedTrees {
    use crate::tests::build_purpose::frontier_with_core;
    macro_rules! core_file {
        ($path:literal) => {
            (
                $path,
                "",
                include_str!(concat!(
                    env!("CARGO_MANIFEST_DIR"),
                    "/../../../../../../../source/library/core/",
                    $path
                )),
            )
        };
    }
    frontier_with_core(
        product,
        "machine builder() {}",
        source_provenance::DependencyScope::Product,
        &[
            core_file!("memory/run.omg"),
            core_file!("memory/extent.omg"),
            core_file!("memory/layout.omg"),
            core_file!("memory/content.omg"),
            core_file!("math/nat.omg"),
            core_file!("proof/algebra.omg"),
            core_file!("memory/access.omg"),
            core_file!("hardware/device.omg"),
            core_file!("types/option.omg"),
            core_file!("types/reflect.omg"),
        ],
    )
}

#[test]
fn run_partition_schemas_bind_live_memberships_to_their_original_inputs() {
    use crate::source_state::domain::ProofFact;
    use language_core::sealed_intrinsics::RunPartitionOperation;
    let mut program =
        run_partition_trees("use {omega}/language/core/memory/run.omg; machine main() {}");
    for (operation, name, number_of_inputs) in [
        (RunPartitionOperation::Split, "split", 1),
        (RunPartitionOperation::Merge, "merge", 2),
    ] {
        let machine = program
            .machines()
            .iter()
            .find(|machine| machine.name.as_str() == name)
            .unwrap()
            .clone();
        let (actual, schema) = program
            .compiler_primitive_schema(machine.symbol)
            .unwrap()
            .unwrap();
        assert_eq!(actual, CompilerPrimitive::RunPartition(operation));
        let inputs = program
            .machine_contracts(&machine)
            .iter()
            .flat_map(|contract| {
                (0..contract.facts.len()).map(|i| contract.facts.handle_at(i as u32))
            })
            .filter(|&id| matches!(program.proof_facts.get(id), ProofFact::Membership(_)))
            .collect::<Vec<_>>();
        assert_eq!(inputs.len(), number_of_inputs);
        let original = program.proof_facts.get(inputs[0]).clone();
        // A different declared index cannot be laundered through the retained Live application.
        let ProofFact::Membership(mut changed) = original.clone() else {
            unreachable!()
        };
        let mut written = program
            .type_reference_table
            .type_reference_handles(changed.domain_arguments)
            .to_vec();
        written.swap(0, 1);
        changed.domain_arguments = program
            .type_reference_table
            .insert_type_reference_handles(written);
        *program.proof_facts.get_mut(inputs[0]) = ProofFact::Membership(changed);
        assert!(program.compiler_primitive_schema(machine.symbol).is_err());
        *program.proof_facts.get_mut(inputs[0]) = original;
        if inputs.len() == 2 {
            let second = program.proof_facts.get(inputs[1]).clone();
            let first = program.proof_facts.get(inputs[0]).clone();
            *program.proof_facts.get_mut(inputs[1]) = first;
            let (_, changed) = program
                .compiler_primitive_schema(machine.symbol)
                .unwrap()
                .unwrap();
            assert_ne!(schema, changed);
            *program.proof_facts.get_mut(inputs[1]) = second;
        }
    }
}

#[test]
fn partition_calls_prepare_their_original_live_inputs_and_the_whole_result() {
    let prepared = crate::prepare_fixture(run_partition_trees(
        r#"
use {omega}/language/core/memory/run.omg as run;
use {omega}/language/core/memory/layout.omg as layout;
use {omega}/language/core/memory/access.omg as access;
use {omega}/language/core/types/reflect.omg as reflect;
data Word { value: u64; }
domain Word::Placed access WordAccess;
data Placed = Word in Word::Placed;
WordAccess satisfies |layout|::AccessPolicy {
    machine plan(schema: |reflect|::TypeSchema) -> |layout|::AccessPlan reaches none {
        |access|::new_plan(@schema, |layout|::Issuance::Unrestricted)
    }
}
machine carry(r: |run|::Run<Placed, Word> in |run|::Run::Live<Placed, Word>, cut: u64)
    -> |run|::Run<Placed, Word> in |run|::Run::Live<Placed, Word>
requires cut <= r.count {
    let parts: |run|::RunParts<Placed, Word> = |run|::split::<Placed, Word>(r, cut);
    |run|::merge::<Placed, Word>(parts.left, parts.right)
}
machine main() {}
"#,
    ));
    let typed = prepared.trees();
    let machine = |name| crate::tests::build_purpose::symbol(typed, name);
    let specialized = |operation| {
        typed
            .machines()
            .iter()
            .find(|machine| {
                typed.machine_type_parameters(machine).is_empty()
                    && typed.sealed_callable(machine.symbol)
                        == Some(
                            language_core::sealed_intrinsics::SealedIntrinsic::CompilerPrimitive(
                                language_core::sealed_intrinsics::CompilerPrimitive::RunPartition(
                                    operation,
                                ),
                            ),
                        )
            })
            .expect("specialized compiler-provided run partition machine")
    };
    let splitter = specialized(language_core::sealed_intrinsics::RunPartitionOperation::Split);
    let merger = specialized(language_core::sealed_intrinsics::RunPartitionOperation::Merge);
    let merger_entry = typed.machine_states(merger).first().unwrap();
    let splitter_entry = typed.machine_states(splitter).first().unwrap();
    let run = typed.normalized_type_identity(merger_entry.return_type);
    let carry = typed.machine_by_symbol(machine("carry")).unwrap();
    let entry = typed.machine_states(carry).first().unwrap();
    assert_eq!(
        run,
        typed.normalized_type_identity(typed.state_parameters(entry)[0].type_reference)
    );
    for (decl, header, live_inputs) in [(splitter, splitter_entry, 1), (merger, merger_entry, 2)] {
        assert!(typed.machine_type_parameters(decl).is_empty());
        assert!(
            !typed.machine_contracts(decl).is_empty() || !typed.state_contracts(header).is_empty()
        );
        for formal in typed.state_parameters(header).iter().take(live_inputs) {
            assert_eq!(typed.normalized_type_identity(formal.type_reference), run);
        }
    }
    assert_ne!(
        typed.normalized_type_identity(splitter_entry.return_type),
        run
    );
}

#[test]
fn actual_generic_catalog_source_produces_complete_typed_schemas() {
    let program = typed(INDEXING, source_admission::SourceOrigin::Toolchain).unwrap();
    assert_eq!(program.machines().len(), 12);
    assert!(
        program.operators().is_empty(),
        "no independent partial header"
    );
    for (name, operation, generics, parameters, contracts) in [
        ("read", CollectionPrimitive::Read, 1, 2, 1),
        ("borrow", CollectionPrimitive::Borrow, 1, 2, 1),
        ("borrow_mut", CollectionPrimitive::BorrowMut, 1, 2, 1),
        ("write", CollectionPrimitive::Write, 1, 3, 1),
        ("range", CollectionPrimitive::Range, 1, 3, 2),
        ("range_mut", CollectionPrimitive::RangeMut, 1, 3, 2),
        ("view", CollectionPrimitive::ArrayView, 2, 1, 1),
        ("view_mut", CollectionPrimitive::ArrayViewMut, 2, 1, 1),
        ("read_array", CollectionPrimitive::ReadArray, 3, 2, 1),
        ("borrow_array", CollectionPrimitive::BorrowArray, 3, 2, 1),
        (
            "borrow_array_mut",
            CollectionPrimitive::BorrowArrayMut,
            3,
            2,
            1,
        ),
        ("write_array", CollectionPrimitive::WriteArray, 3, 3, 1),
    ] {
        let machine = program
            .machines()
            .iter()
            .find(|machine| machine.name.as_str() == name)
            .unwrap();
        assert_eq!(program.machine_type_parameters(machine).len(), generics);
        assert_eq!(machine.lifetime_parameters.len(), 1);
        let Some([entry]) = program.machine_states(machine).as_array() else {
            panic!("one real entry signature")
        };
        assert_eq!(program.state_parameters(entry).len(), parameters);
        assert_eq!(
            program.machine_contracts(machine).len() + program.state_contracts(entry).len(),
            contracts
        );
        let (actual, schema) = program
            .compiler_primitive_schema(machine.symbol)
            .unwrap_or_else(|error| {
                panic!(
                    "{name}: {error:?}; header={machine:#?}; inputs={:?}; output={:?}",
                    program
                        .state_parameters(entry)
                        .iter()
                        .map(|parameter| (
                            parameter.symbol,
                            program
                                .type_reference_table
                                .type_reference(parameter.type_reference),
                            program
                                .type_reference_table
                                .operand_lifetime_owner(parameter.type_reference),
                            program
                                .type_reference_table
                                .operand_lifetimes(parameter.type_reference)
                        ))
                        .collect::<Vec<_>>(),
                    program
                        .type_reference_table
                        .type_reference(entry.return_type)
                )
            })
            .expect("exact source custody");
        assert_eq!(actual, CompilerPrimitive::Collection(operation));
        assert!(program.type_identity_text(schema).is_some());
        if let Some(view) = program.machine_token_binding_by_symbol(machine.symbol) {
            assert_eq!(view.parameters, entry.parameters);
            assert_eq!(view.contracts, machine.contracts);
        }
    }
}

#[test]
fn collection_primitive_headers_reject_altered_bounds_binders_lifetimes_and_contracts() {
    use crate::source_state::data::TypeParameterKind;
    use crate::source_state::name::Identifier;
    use crate::source_state::types::TypeReferenceNode;
    use language_core::operator_spelling::OperatorSpelling;

    let base = || typed(INDEXING, source_admission::SourceOrigin::Toolchain).unwrap();
    let machine_index = |program: &crate::source_state::TypedTrees, name: &str| {
        program
            .machines()
            .iter()
            .position(|machine| machine.name.as_str() == name)
            .unwrap()
    };

    // Removing [copy] from read's Element loses catalog custody.
    let mut missing_copy = base();
    let read_idx = machine_index(&missing_copy, "read");
    let element_param = missing_copy.machines()[read_idx].type_parameters.start();
    missing_copy
        .data_type_parameters
        .mutate_handle(element_param, |parameter| {
            parameter.bounds.multiplicity = language_core::Multiplicity::Affine;
        });
    assert!(
        missing_copy
            .compiler_primitive_schema(missing_copy.machines()[read_idx].symbol)
            .is_err()
    );

    // Adding [copy] to borrow's Element loses catalog custody.
    let mut extra_copy = base();
    let borrow_idx = machine_index(&extra_copy, "borrow");
    let element_param = extra_copy.machines()[borrow_idx].type_parameters.start();
    extra_copy
        .data_type_parameters
        .mutate_handle(element_param, |parameter| {
            parameter.bounds.multiplicity = language_core::Multiplicity::Unrestricted;
        });
    assert!(
        extra_copy
            .compiler_primitive_schema(extra_copy.machines()[borrow_idx].symbol)
            .is_err()
    );

    // Changing view's Extent binder from const u64 to type loses catalog custody.
    let mut wrong_kind = base();
    let view_idx = machine_index(&wrong_kind, "view");
    let extent_param = wrong_kind.machines()[view_idx].type_parameters.handle_at(1);
    wrong_kind
        .data_type_parameters
        .mutate_handle(extent_param, |parameter| {
            parameter.kind = TypeParameterKind::Type;
        });
    assert!(
        wrong_kind
            .compiler_primitive_schema(wrong_kind.machines()[view_idx].symbol)
            .is_err()
    );

    // Removing read's requires clause loses catalog custody.
    let mut missing_requires = base();
    let read_idx = machine_index(&missing_requires, "read");
    missing_requires.machine_mut(read_idx).contracts = arena::HandleSpan::empty();
    let entry = missing_requires.machines()[read_idx].states.start();
    missing_requires.machine_states.get_mut(entry).contracts = arena::HandleSpan::empty();
    assert!(
        missing_requires
            .compiler_primitive_schema(missing_requires.machines()[read_idx].symbol)
            .is_err()
    );

    // Removing range's ensures clause loses catalog custody.
    let mut missing_ensures = base();
    let range_idx = machine_index(&missing_ensures, "range");
    let range_contracts = missing_ensures.machines()[range_idx].contracts;
    assert_eq!(range_contracts.len(), 2);
    missing_ensures.machine_mut(range_idx).contracts =
        arena::HandleSpan::from_parts(range_contracts.start(), 1);
    assert!(
        missing_ensures
            .compiler_primitive_schema(missing_ensures.machines()[range_idx].symbol)
            .is_err()
    );

    // Removing [] from read or adding [] to borrow loses catalog custody.
    let mut missing_token = base();
    let read_idx = machine_index(&missing_token, "read");
    missing_token.machine_mut(read_idx).spelling = None;
    assert!(
        missing_token
            .compiler_primitive_schema(missing_token.machines()[read_idx].symbol)
            .is_err()
    );

    let mut unexpected_token = base();
    let borrow_idx = machine_index(&unexpected_token, "borrow");
    unexpected_token.machine_mut(borrow_idx).spelling = Some(OperatorSpelling::Index);
    assert!(
        unexpected_token
            .compiler_primitive_schema(unexpected_token.machines()[borrow_idx].symbol)
            .is_err()
    );

    // Strengthening borrow's result access from shared to mutable loses catalog custody.
    let mut wrong_access = base();
    let borrow_idx = machine_index(&wrong_access, "borrow");
    let entry = wrong_access.machines()[borrow_idx].states.start();
    let ret = wrong_access.machine_states.get(entry).return_type;
    let mut replacement = wrong_access
        .type_reference_table
        .type_reference(ret)
        .clone();
    let TypeReferenceNode::Reference { access, .. } = &mut replacement else {
        panic!("borrow returns a reference");
    };
    *access = language_core::ReferenceAccess::Mutable;
    wrong_access
        .type_reference_table
        .substitute_node(ret, replacement);
    assert!(
        wrong_access
            .compiler_primitive_schema(wrong_access.machines()[borrow_idx].symbol)
            .is_err()
    );

    // Rebinding borrow's result lifetime to another binder loses catalog custody.
    let mut wrong_lifetime = base();
    let borrow_idx = machine_index(&wrong_lifetime, "borrow");
    wrong_lifetime
        .machine_mut(borrow_idx)
        .lifetime_parameters
        .push(Identifier::generated("other"));
    let entry = wrong_lifetime.machines()[borrow_idx].states.start();
    let ret = wrong_lifetime.machine_states.get(entry).return_type;
    let mut replacement = wrong_lifetime
        .type_reference_table
        .type_reference(ret)
        .clone();
    let TypeReferenceNode::Reference { lifetime, .. } = &mut replacement else {
        panic!("borrow returns a reference");
    };
    *lifetime = Some(Identifier::generated("other"));
    wrong_lifetime
        .type_reference_table
        .substitute_node(ret, replacement);
    assert!(
        wrong_lifetime
            .compiler_primitive_schema(wrong_lifetime.machines()[borrow_idx].symbol)
            .is_err()
    );

    // Dropping terminates or crashes none loses catalog custody.
    let mut no_termination = base();
    let read_idx = machine_index(&no_termination, "read");
    no_termination
        .machine_mut(read_idx)
        .termination_plan
        .interface = source_declarations::TerminationInterface::Published(
        source_declarations::TerminationGuarantee::NoGuarantee,
    );
    assert!(
        no_termination
            .compiler_primitive_schema(no_termination.machines()[read_idx].symbol)
            .is_err()
    );

    let mut no_crash_ceiling = base();
    let read_idx = machine_index(&no_crash_ceiling, "read");
    no_crash_ceiling
        .machine_mut(read_idx)
        .declares_no_crash_route = false;
    assert!(
        no_crash_ceiling
            .compiler_primitive_schema(no_crash_ceiling.machines()[read_idx].symbol)
            .is_err()
    );
}

#[test]
fn collection_primitive_calls_instantiate_types_extents_bounds_and_borrowed_lifetimes() {
    use crate::source_state::types::TypeReferenceNode;

    let indexing_trees = |product: &str| {
        crate::tests::build_purpose::frontier_with_core(
            product,
            "machine builder() {}",
            source_provenance::DependencyScope::Product,
            &[("collections/indexing.omg", "indexing", INDEXING)],
        )
    };

    let product = r#"
use {omega}/language/core/collections/indexing.omg as indexing;
data Ticket { id: u32; }

machine use_copy(items: @[u32], arr: @[u32; 4], i: u64, s: i32) -> u32
requires i < items.length && 0 <= s && s < 4
{
    let a: u32 = |indexing|::read::<u32>(items, i);
    let b: u32 = |indexing|::read_array::<u32, 4, i32>(arr, s);
    a + b
}

machine use_borrowed<'a>(
    items: @'a [Ticket],
    mut_items: @'a mutable [Ticket],
    arr: @'a [Ticket; 4],
    mut_arr: @'a mutable [Ticket; 4],
    i: u64,
    s: i32,
    t1: Ticket,
    t2: Ticket
) -> @'a Ticket
requires i < items.length && i < mut_items.length && 0 <= s && s < 4
{
    let elem: @'a Ticket = |indexing|::borrow::<Ticket>(items, i);
    let _elem_mut: @'a mutable Ticket = |indexing|::borrow_mut::<Ticket>(mut_items, i);
    let _sub: @'a [Ticket] = |indexing|::range::<Ticket>(items, 0u64, i);
    let _sub_mut: @'a mutable [Ticket] = |indexing|::range_mut::<Ticket>(mut_items, 0u64, i);
    let _slice: @'a [Ticket] = |indexing|::view::<Ticket, 4>(arr);
    let _slice_mut: @'a mutable [Ticket] = |indexing|::view_mut::<Ticket, 4>(mut_arr);
    let _arr_elem: @'a Ticket = |indexing|::borrow_array::<Ticket, 4, i32>(arr, s);
    let _arr_mut: @'a mutable Ticket = |indexing|::borrow_array_mut::<Ticket, 4, i32>(mut_arr, s);
    |indexing|::write::<Ticket>(mut_items, i, t1);
    |indexing|::write_array::<Ticket, 4, i32>(mut_arr, s, t2);
    elem
}

machine main() {}
"#;

    let prepared = crate::prepare_fixture(indexing_trees(product));
    let typed = prepared.trees();

    for (primitive, returns_borrowed) in [
        (CollectionPrimitive::Read, false),
        (CollectionPrimitive::Borrow, true),
        (CollectionPrimitive::BorrowMut, true),
        (CollectionPrimitive::Write, false),
        (CollectionPrimitive::Range, true),
        (CollectionPrimitive::RangeMut, true),
        (CollectionPrimitive::ArrayView, true),
        (CollectionPrimitive::ArrayViewMut, true),
        (CollectionPrimitive::ReadArray, false),
        (CollectionPrimitive::BorrowArray, true),
        (CollectionPrimitive::BorrowArrayMut, true),
        (CollectionPrimitive::WriteArray, false),
    ] {
        let specialized = typed
            .machines()
            .iter()
            .find(|machine| {
                typed.machine_type_parameters(machine).is_empty()
                    && typed.sealed_callable(machine.symbol)
                        == Some(
                            language_core::sealed_intrinsics::SealedIntrinsic::CompilerPrimitive(
                                CompilerPrimitive::Collection(primitive),
                            ),
                        )
            })
            .unwrap_or_else(|| {
                let machines = typed
                    .machines()
                    .iter()
                    .map(|m| {
                        (
                            m.name.as_str().to_owned(),
                            typed.machine_type_parameters(m).len(),
                            typed.sealed_callable(m.symbol),
                        )
                    })
                    .collect::<Vec<_>>();
                panic!(
                    "expected specialized header for {primitive:?}; machines={machines:?}; deferred={:?}",
                    typed.deferred_refusals
                )
            });
        assert_eq!(specialized.lifetime_parameters.len(), 1);
        let [entry] = typed.machine_states(specialized).as_array().unwrap();
        assert!(
            !typed.machine_contracts(specialized).is_empty()
                || !typed.state_contracts(entry).is_empty(),
            "specialized {primitive:?} must retain its contract"
        );
        let first_param = typed.state_parameters(entry)[0].type_reference;
        let TypeReferenceNode::Reference {
            lifetime: Some(input_life),
            ..
        } = typed.type_reference_table.type_reference(first_param)
        else {
            panic!("first parameter of {primitive:?} must be a lifetime-bearing reference");
        };
        assert_eq!(
            input_life.as_str(),
            specialized.lifetime_parameters[0].as_str()
        );
        if returns_borrowed {
            let TypeReferenceNode::Reference {
                lifetime: Some(result_life),
                ..
            } = typed.type_reference_table.type_reference(entry.return_type)
            else {
                panic!("borrowed result of {primitive:?} must preserve its lifetime");
            };
            assert_eq!(result_life.as_str(), input_life.as_str());
        }
    }

    // Instantiating by-copy `read` with an affine element must be rejected.
    let affine_read = r#"
use {omega}/language/core/collections/indexing.omg as indexing;
data Ticket { id: u32; }
machine bad(items: @[Ticket], i: u64) -> Ticket
requires i < items.length
{
    |indexing|::read::<Ticket>(items, i)
}
machine main() {}
"#;
    let failure = crate::preparation::prepare_typed_trees(indexing_trees(affine_read), &[], &[]);
    assert!(
        failure.is_err(),
        "by-copy read must reject an affine element instantiation"
    );
}

#[test]
fn all_twelve_core_indexing_operations_lower_check_and_execute_without_forwarding_calls() {
    use crate::tests::*;
    use terminal_psi::OperationKind;

    let judge_indexing = |product: &str| {
        let typed = crate::prepare_fixture(crate::tests::build_purpose::frontier_with_core(
            product,
            "machine builder() {}",
            source_provenance::DependencyScope::Product,
            &[("collections/indexing.omg", "indexing", INDEXING)],
        ));
        let entry = typed
            .trees()
            .machines()
            .iter()
            .find(|machine| machine.name.as_str() == "main")
            .unwrap()
            .symbol;
        let verdicts = crate::judge_compilation(
            crate::lowering::prepare_compilation(
                &typed,
                crate::lowering::Compilation {
                    calling: None,
                    providers: None,
                    declaration_metadata: &[],
                    entries: &[entry],
                    subjects: &[Some(crate::tests::build_purpose::package())],
                    purpose: source_provenance::DependencyScope::Product,
                    selected: &[],
                    bindings: &[],
                    supplies: &[],
                },
                terminal_codec::TerminalPublication::Invocation,
            )
            .expect("indexing fixture must lower")
            .program,
        );
        crate::tests::entryless::whole_subject_result(verdicts)
    };

    let run_u32 = |accepted: crate::AcceptedClosure| -> u32 {
        let publication = accepted.publish_invocation().unwrap();
        let program =
            terminal_interpreter::TerminalProgram::borrow(publication.artifact.view()).unwrap();
        let mut instance = program.instantiate(Default::default()).unwrap();
        let status = instance
            .invoke(&mut terminal_work::WorkMeter::with_budget(20_000))
            .unwrap();
        let terminal_interpreter::TerminalExecutionStatus::Complete(
            terminal_interpreter::TerminalExecutionResult::Scalar(
                terminal_interpreter::TerminalScalarValue::Integer {
                    value: semantic_vocabulary::IntegerValue::Unsigned(value),
                    ..
                },
            ),
        ) = status
        else {
            panic!("expected u32 completion, got {status:?}");
        };
        u32::try_from(value).unwrap()
    };

    let named_program = r#"
use {omega}/language/core/collections/indexing.omg as indexing;

machine take_ref(r: @u32) -> u32 { $r }
machine set_ref(r: @mutable u32, v: u32) { $r = v; }

machine main() -> u32 {
    mutable nums: [u32; 4] = [10u32, 20u32, 30u32, 40u32];
    |indexing|::write_array::<u32, 4, i32>(@mutable nums, 1i32, 25u32);
    let a: u32 = |indexing|::read_array::<u32, 4, i32>(@nums, 1i32);
    let b: u32 = take_ref(|indexing|::borrow_array::<u32, 4, i32>(@nums, 2i32));
    set_ref(|indexing|::borrow_array_mut::<u32, 4, i32>(@mutable nums, 3i32), 45u32);

    let mv: @mutable [u32] = |indexing|::view_mut::<u32, 4>(@mutable nums);
    let sub_mut: @mutable [u32] = |indexing|::range_mut::<u32>(mv, 1u64, 4u64);
    |indexing|::write::<u32>(sub_mut, 0u64, 27u32);
    set_ref(|indexing|::borrow_mut::<u32>(sub_mut, 2u64), 50u32);

    let sv: @[u32] = |indexing|::view::<u32, 4>(@nums);
    let sub: @[u32] = |indexing|::range::<u32>(sv, 1u64, 4u64);
    let c: u32 = |indexing|::read::<u32>(sub, 0u64);
    let d: u32 = take_ref(|indexing|::borrow::<u32>(sub, 2u64));

    mutable bytes: [u8; 3] = [1u8, 2u8, 3u8];
    let bmv: @mutable [u8] = |indexing|::view_mut::<u8, 3>(@mutable bytes);
    |indexing|::write::<u8>(bmv, 1u64, 9u8);
    let bsv: @[u8] = |indexing|::view::<u8, 3>(@bytes);
    let bsub: @[u8] = |indexing|::range::<u8>(bsv, 1u64, 3u64);
    let e: u8 = |indexing|::read::<u8>(bsub, 0u64);

    a +% b +% c +% d +% (e as u32)
}
"#;

    let bracket_program = r#"
machine take_ref(r: @u32) -> u32 { $r }
machine set_ref(r: @mutable u32, v: u32) { $r = v; }

machine main() -> u32 {
    mutable nums: [u32; 4] = [10u32, 20u32, 30u32, 40u32];
    nums[1u64] = 25u32;
    let a: u32 = nums[1u64];
    let b: u32 = take_ref(@nums[2u64]);
    set_ref(@mutable nums[3u64], 45u32);

    mutable mv: @mutable [u32] = @mutable nums[..];
    let sub_mut: @mutable [u32] = @mutable mv[1u64..4u64];
    sub_mut[0u64] = 27u32;
    set_ref(@mutable sub_mut[2u64], 50u32);

    let sv: @[u32] = @nums[..];
    let sub: @[u32] = @sv[1u64..4u64];
    let c: u32 = sub[0u64];
    let d: u32 = take_ref(@sub[2u64]);

    mutable bytes: [u8; 3] = [1u8, 2u8, 3u8];
    let bmv: @mutable [u8] = @mutable bytes[..];
    bmv[1u64] = 9u8;
    let bsv: @[u8] = @bytes[..];
    let bsub: @[u8] = @bsv[1u64..3u64];
    let e: u8 = bsub[0u64];

    a +% b +% c +% d +% (e as u32)
}
"#;

    for (label, source) in [("named", named_program), ("bracket", bracket_program)] {
        let verdict = judge_indexing(source).unwrap_or_else(|e| {
            panic!("{label} indexing program must compile and check: {e:?}");
        });
        let RouteVerdict::Accepted(accepted) = verdict else {
            panic!("{label} indexing program must be accepted: {verdict:?}");
        };
        // Zero forwarding calls: only `main`, `take_ref`, and `set_ref` exist
        // in the checked Terminal Psi module; every core indexing operation
        // lowers directly to its sealed primitive with no helper machine.
        assert_eq!(
            accepted.elaboration.module.machines.len(),
            3,
            "{label} must emit no helper/forwarding machines for core indexing"
        );
        let entry_machine = &accepted.elaboration.module.machines[0];
        let boundary_calls = entry_machine
            .operations()
            .filter(|op| matches!(op.kind, OperationKind::BoundaryCall { .. }))
            .count();
        assert_eq!(
            boundary_calls, 0,
            "{label} must emit zero boundary/forwarding calls for core indexing"
        );
        // 25 + 30 + 27 + 50 + 9 = 141
        assert_eq!(run_u32(*accepted), 141, "{label} Psi execution result");
    }

    // Out-of-bounds negative twins for both named and bracket forms reject on
    // `ObligationKind::CollectionRequirement`.
    for (label, bad_source) in [
        (
            "named slice OOB",
            r#"
use {omega}/language/core/collections/indexing.omg as indexing;
machine main(items: @[u32], i: u64) -> u32 {
    |indexing|::read::<u32>(items, i)
}
"#,
        ),
        (
            "bracket slice OOB",
            r#"
machine main(items: @[u32], i: u64) -> u32 {
    items[i]
}
"#,
        ),
        (
            "named array OOB",
            r#"
use {omega}/language/core/collections/indexing.omg as indexing;
machine main(arr: @[u32; 4], s: i32) -> u32
requires s < 4i32
{
    |indexing|::read_array::<u32, 4, i32>(arr, s)
}
"#,
        ),
        (
            "bracket range OOB",
            r#"
machine main(items: @[u8], a: u64, b: u64) -> u64
requires b <= items.length
{
    let sub: @[u8] = @items[a..b];
    sub.length
}
"#,
        ),
    ] {
        let verdict = judge_indexing(bad_source).unwrap();
        assert!(
            matches!(&verdict, RouteVerdict::Rejected { unproved, .. }
                if unproved.iter().any(|row| matches!(row.kind, ObligationKind::CollectionRequirement { .. }))),
            "{label} must reject on CollectionRequirement: {verdict:?}"
        );
    }
}

#[test]
fn indexing_proves_whole_contract_including_extra_requires_clauses_for_named_and_bracket_calls() {
    use crate::tests::*;
    // Part A: An authored `machine []` operator with an extra well-formed
    // requirement beyond bounds must pass when the whole contract is proved and
    // reject when only bounds are proved, for both named and bracket calls.
    let authored_operator = |call_expr: &str, extra_req: &str| {
        format!(
            r#"
data CheckedPair {{
    armed: u32;
    items: [u32; 2];
}}
machine [] at(pair: @CheckedPair, index: u64) -> u32
requires index < 2u64
requires pair.armed == 1u32
{{
    pair.items[index]
}}
machine entry(pair: @CheckedPair, i: u64) -> u32
requires i < 2u64 {extra_req}
{{
    {call_expr}
}}
"#
        )
    };
    for (label, call_expr) in [
        ("bracket operator", "pair[i]"),
        ("named operator", "at(pair, i)"),
    ] {
        let passes = crate::judge(crate::tests::boundary_calls::invocation(
            crate::tests::boundary_calls::typed(&authored_operator(
                call_expr,
                "&& pair.armed == 1u32",
            )),
        ))
        .unwrap();
        assert!(
            matches!(passes, RouteVerdict::Accepted(_)),
            "{label} with whole contract proved must pass: {passes:?}"
        );
        let bounds_only = crate::judge(crate::tests::boundary_calls::invocation(
            crate::tests::boundary_calls::typed(&authored_operator(call_expr, "")),
        ))
        .unwrap();
        assert!(
            matches!(&bounds_only, RouteVerdict::Rejected { unproved, .. }
            if unproved.iter().any(|row| {
                matches!(row.kind, ObligationKind::CallRequirement { .. })
                    && row.statement.contains("pair.armed == 1")
            })),
            "{label} with only bounds proved must reject on extra requirement: {bounds_only:?}"
        );
    }

    // Part B: A sealed `CollectionOperationContract` with an extra well-formed
    // `requires` clause beyond its bound must discharge ALL clauses through
    // ordinary obligation checking: passes when whole contract holds, rejects
    // on `CollectionRequirement { clause: 1 }` when only bounds hold.
    let u64_scalar = ScalarType::Integer(
        semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64)
            .unwrap(),
    );
    let u64_int = u64_scalar.as_integer().unwrap();
    let add_extra_clause = |mut elab: crate::lowering::Elaboration,
                            extra: Proposition|
     -> crate::lowering::Elaboration {
        let machine_id = id::<MachineId>(1);
        let tables = elab.tables.machines.get_mut(machine_id).unwrap();
        let (contract_id, point) = {
            let (cid, row) = tables
                .collection_contracts
                .iter()
                .next()
                .expect("at least one collection contract");
            (cid, row.point)
        };
        let extra_ob = tables
            .obligations
            .push(terminal_check_tables::obligations::ObligationRow {
                kind: ObligationKind::CollectionRequirement {
                    contract: contract_id,
                    clause: 1,
                },
                created_at: point,
            });
        elab.sources
            .get_mut(machine_id)
            .unwrap()
            .obligations
            .push(SourceOrigin::Unpositioned(Unpositioned::SpanAbsent).into());
        let row = tables.collection_contracts.get_mut(contract_id).unwrap();
        row.requires.push(extra);
        row.requirement_obligations.push(extra_ob);
        elab
    };

    let positive_index = Proposition::LessThan(
        ScalarTerm::integer(u64_int, semantic_vocabulary::IntegerValue::Unsigned(0)).unwrap(),
        ScalarTerm::value(id::<ValueId>(1), u64_scalar),
    );
    for (label, source_ok, source_bounds_only) in [
        (
            "slice read",
            "machine entry(items: @[u8], i: u64) -> u8 requires 0u64 < i && i < items.length { items[i] }",
            "machine entry(items: @[u8], i: u64) -> u8 requires i < items.length { items[i] }",
        ),
        (
            "slice range",
            "machine entry(items: @[u8], a: u64, b: u64) -> u64 requires 0u64 < a && a <= b && b <= items.length { let s: @[u8] = @items[a..b]; s.length }",
            "machine entry(items: @[u8], a: u64, b: u64) -> u64 requires a <= b && b <= items.length { let s: @[u8] = @items[a..b]; s.length }",
        ),
        (
            "fixed array read",
            "machine entry(arr: @[u32; 4], i: u64) -> u32 requires 0u64 < i && i < 4u64 { arr[i] }",
            "machine entry(arr: @[u32; 4], i: u64) -> u32 requires i < 4u64 { arr[i] }",
        ),
    ] {
        let ok_elab = crate::tests::boundary_calls::invocation(
            crate::tests::boundary_calls::typed(source_ok),
        )
        .unwrap();
        let accepted = crate::judge(Ok(add_extra_clause(ok_elab, positive_index.clone()))).unwrap();
        assert!(
            matches!(accepted, RouteVerdict::Accepted(_)),
            "{label} with extra clause proved must pass: {accepted:?}"
        );

        let bounds_elab = crate::tests::boundary_calls::invocation(
            crate::tests::boundary_calls::typed(source_bounds_only),
        )
        .unwrap();
        let rejected =
            crate::judge(Ok(add_extra_clause(bounds_elab, positive_index.clone()))).unwrap();
        assert!(
            matches!(&rejected, RouteVerdict::Rejected { unproved, .. }
                if unproved.iter().any(|row| matches!(row.kind, ObligationKind::CollectionRequirement { clause: 1, .. }))),
            "{label} with only bounds proved must reject on CollectionRequirement clause 1: {rejected:?}"
        );
    }
}

#[test]
fn bracket_indexing_and_ranging_refuse_without_authentic_toolchain_indexing_catalog() {
    use crate::tests::*;
    use std::sync::Arc;

    let elaborate_with_catalog = |product: &str, forged_user_catalog: bool| {
        let mut sources = crate::source_inputs::SourceMap::default();
        let package = semantic_vocabulary::PackageKeyIdentity::from_digest([0x5a; 32]).unwrap();
        let id = sources
            .add_checked_instance(
                "pkg/main.omg".into(),
                product,
                "pkg".into(),
                Some(package),
                source_admission::SourceOrigin::User,
                source_admission::SourceResolutionStratum::Base,
                source_provenance::DependencyScope::Product,
            )
            .source_id;
        let tokens = crate::frontend_fixture::Lexer::new(product)
            .tokenize()
            .unwrap();
        let mut syntax = crate::frontend_fixture::parse_syntax_trees_with_id(id, &tokens).unwrap();
        if forged_user_catalog {
            let fake_id = sources
                .add_checked_instance(
                    "core/collections/indexing.omg".into(),
                    INDEXING,
                    "core".into(),
                    Some(package),
                    source_admission::SourceOrigin::User,
                    source_admission::SourceResolutionStratum::Base,
                    source_provenance::DependencyScope::Product,
                )
                .source_id;
            let fake_tokens = crate::frontend_fixture::Lexer::new(INDEXING)
                .tokenize()
                .unwrap();
            crate::frontend_fixture::parse(&mut syntax, fake_id, &fake_tokens).unwrap();
        }
        let resolved = match crate::resolution::test_support::resolve_complete(
            crate::resolution::ResolutionRequest {
                syntax,
                sources: Some(Arc::new(sources)),
                top_level_bindings: Vec::new(),
                retained_base: None,
            },
        ) {
            Ok(resolved) => resolved,
            Err(diagnostics) => {
                assert!(
                    forged_user_catalog,
                    "missing catalog should reach stage 05 lowering, not fail resolution: {diagnostics:?}"
                );
                return Err(Refusal {
                    reason: RefusalReason::Unsupported,
                    site: terminal_check_tables::RefusalSite::Machine(
                        MachineId::new(1).unwrap(),
                        Construct::Machine,
                    ),
                    source_span: None,
                    detail: diagnostics
                        .iter()
                        .map(|d| d.message.as_str())
                        .collect::<Vec<_>>()
                        .join("; "),
                    obligation: None,
                });
            }
        };
        let typed = crate::typing::lower_symbol_resolved_trees(&resolved).unwrap();
        let entry = typed
            .machines()
            .iter()
            .find(|machine| machine.name.as_str() == "entry")
            .unwrap()
            .symbol;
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
            terminal_codec::TerminalPublication::Invocation,
        )
    };

    for (label, source) in [
        (
            "byte slice index",
            "machine entry(items: @[u8], i: u64) -> u8 requires i < items.length { items[i] }",
        ),
        (
            "element slice index",
            "machine entry(items: @[u32], i: u64) -> u32 requires i < items.length { items[i] }",
        ),
        (
            "fixed array index",
            "machine entry(arr: @[u32; 4], i: u64) -> u32 requires i < 4u64 { arr[i] }",
        ),
        (
            "slice range",
            "machine entry(items: @[u8], a: u64, b: u64) -> u64 requires a <= b && b <= items.length { let s: @[u8] = @items[a..b]; s.length }",
        ),
        (
            "array view",
            "machine entry(arr: @[u32; 4]) -> u64 { let v: @[u32] = @arr[..]; v.length }",
        ),
    ] {
        for (mode, forged) in [("missing catalog", false), ("forged user catalog", true)] {
            let Err(refusal) = elaborate_with_catalog(source, forged) else {
                panic!("{label} ({mode}) must refuse with no declaration-free fallback");
            };
            if forged {
                assert!(
                    refusal
                        .detail
                        .contains("neither a boundary signature nor a compiler-catalog primitive")
                        || refusal
                            .detail
                            .contains("core indexing operation has no authenticated declaration"),
                    "{label} ({mode}) unexpected refusal: {refusal:?}"
                );
            } else {
                assert!(
                    refusal
                        .detail
                        .contains("core indexing operation has no authenticated declaration"),
                    "{label} ({mode}) unexpected refusal: {refusal:?}"
                );
            }
        }
    }
}

#[test]
fn stage_06_retires_independent_bounds_admission_and_rejects_forged_collection_contracts() {
    use crate::tests::*;
    let base_slice = crate::tests::boundary_calls::invocation(crate::tests::boundary_calls::typed(
        "machine entry(left: @[u8], right: @[u8], i: u64, j: u64) -> u8
         requires i < left.length && j < right.length {
             let _r: u64 = right.length;
             left[i]
         }",
    ))
    .unwrap();
    assert!(matches!(
        crate::judge(Ok(base_slice.clone())).unwrap(),
        RouteVerdict::Accepted(_)
    ));

    // 1. Replacing CollectionRequirement with OperationSafety and dropping the
    //    CollectionOperationContract must refuse (no independent bounds-only admission).
    {
        let mut bypassed = base_slice.clone();
        let tables = bypassed
            .tables
            .machines
            .get_mut(id::<MachineId>(1))
            .unwrap();
        let (contract_id, site, term_ob) = {
            let (cid, row) = tables.collection_contracts.iter().next().unwrap();
            (cid, row.site, row.terminal_obligation.unwrap())
        };
        tables.obligations.get_mut(term_ob).unwrap().kind =
            ObligationKind::OperationSafety { site };
        let _ = contract_id;
        tables.collection_contracts = Default::default();
        let err = crate::judge(Ok(bypassed)).unwrap_err();
        assert_eq!(err.reason, RefusalReason::ForeignIdentity, "{err:?}");
    }

    // 2. Weakening the contract's `requires[0]` clause to `Truth` must refuse.
    {
        let mut weakened = base_slice.clone();
        let tables = weakened
            .tables
            .machines
            .get_mut(id::<MachineId>(1))
            .unwrap();
        let cid = tables.collection_contracts.iter().next().unwrap().0;
        tables.collection_contracts.get_mut(cid).unwrap().requires[0] = Proposition::Truth;
        let err = crate::judge(Ok(weakened)).unwrap_err();
        assert_eq!(err.reason, RefusalReason::ForeignIdentity, "{err:?}");
        assert!(
            err.detail
                .contains("does not cover the terminal index/range bound"),
            "{err:?}"
        );
    }

    // 3. Altering `scalar_actuals[0]` to a different value must refuse.
    {
        let mut altered_selector = base_slice.clone();
        let tables = altered_selector
            .tables
            .machines
            .get_mut(id::<MachineId>(1))
            .unwrap();
        let cid = tables.collection_contracts.iter().next().unwrap().0;
        let row = tables.collection_contracts.get_mut(cid).unwrap();
        let orig = row.scalar_actuals[0];
        let other = tables
            .values
            .iter()
            .find_map(|(vid, _)| (vid != orig).then_some(vid))
            .unwrap();
        row.scalar_actuals[0] = other;
        let err = crate::judge(Ok(altered_selector)).unwrap_err();
        assert_eq!(err.reason, RefusalReason::ForeignIdentity, "{err:?}");
    }

    // 4. Substituting a sibling view's length in `collection_length` must refuse.
    {
        let mut sibling_length = base_slice.clone();
        let tables = sibling_length
            .tables
            .machines
            .get_mut(id::<MachineId>(1))
            .unwrap();
        let cid = tables.collection_contracts.iter().next().unwrap().0;
        let row = tables.collection_contracts.get_mut(cid).unwrap();
        let orig_len = row.collection_length.unwrap();
        let other_len = tables
            .values
            .iter()
            .find_map(|(vid, _)| (vid != orig_len).then_some(vid))
            .unwrap();
        row.collection_length = Some(other_len);
        let err = crate::judge(Ok(sibling_length)).unwrap_err();
        assert_eq!(err.reason, RefusalReason::ForeignIdentity, "{err:?}");
    }

    // 5. Altering `extent` on a fixed-array `RuntimeIndex` contract must refuse.
    {
        let base_array =
            crate::tests::boundary_calls::invocation(crate::tests::boundary_calls::typed(
                "machine entry(arr: @[u32; 4], i: u64) -> u32 requires i < 4u64 { arr[i] }",
            ))
            .unwrap();
        assert!(matches!(
            crate::judge(Ok(base_array.clone())).unwrap(),
            RouteVerdict::Accepted(_)
        ));
        let mut altered_extent = base_array;
        let tables = altered_extent
            .tables
            .machines
            .get_mut(id::<MachineId>(1))
            .unwrap();
        let cid = tables.collection_contracts.iter().next().unwrap().0;
        let u64_int =
            semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64)
                .unwrap();
        tables.collection_contracts.get_mut(cid).unwrap().extent = Some(
            ScalarTerm::integer(u64_int, semantic_vocabulary::IntegerValue::Unsigned(8)).unwrap(),
        );
        let err = crate::judge(Ok(altered_extent)).unwrap_err();
        assert_eq!(err.reason, RefusalReason::ForeignIdentity, "{err:?}");
    }
}

#[test]
fn published_collection_contracts_verify_on_receiving_host_and_reject_tampered_bounds() {
    use crate::tests::*;
    let source = r#"
machine entry(left: @[u8], right: @[u8], arr: @[u32; 4], i: u64, j: u64, a: u64, b: u64) -> u64
requires i < left.length && j < right.length && i < 4u64 && a <= b && b <= left.length
{
    let _r: u64 = right.length;
    let sub: @[u8] = @left[a..b];
    let byte: u8 = left[i];
    let elem: u32 = arr[i];
    (byte as u64) +% (elem as u64) +% sub.length
}
"#;
    let verdict = crate::judge(crate::tests::boundary_calls::lower_boundary(
        crate::tests::boundary_calls::typed(source),
        terminal_codec::TerminalPublication::Portable,
    ))
    .unwrap();
    let RouteVerdict::Accepted(accepted) = verdict else {
        panic!("indexing program must be accepted: {verdict:?}");
    };
    let seals = accepted.seals.clone();
    let publication = accepted.publish().unwrap();
    let module = terminal_codec::decode_module(publication.artifact.semantic_bytes()).unwrap();
    terminal_codec::sealing::prepare_received_execution(&module)
        .expect("receiving verifier must accept authentic published collection seals");
    terminal_codec::EvidenceSealValidator::new(&module, &seals)
        .validate_all()
        .expect("receiving seal validator must accept authentic published collection seals");

    // Tamper 1: alter the selector on `ByteSequenceRead` from `i` to `j`.
    {
        let mut tampered = module.clone();
        let j_val = tampered.machines[0].parameters[1].id;
        let mut changed = false;
        for block in &mut tampered.machines[0].blocks {
            for op in &mut block.operations {
                if let terminal_psi::OperationKind::ByteSequenceRead { index, .. } = &mut op.kind {
                    *index = j_val;
                    changed = true;
                }
            }
        }
        assert!(changed);
        terminal_codec::EvidenceSealValidator::new(&tampered, &seals)
            .validate_all()
            .expect_err("altered selector must fail receiving-host seal validation");
    }

    // Tamper 2: substitute sibling view `right`'s length on `ByteSequenceRead`.
    {
        let mut tampered = module.clone();
        let mut lengths = Vec::new();
        for block in &tampered.machines[0].blocks {
            for op in &block.operations {
                if matches!(
                    op.kind,
                    terminal_psi::OperationKind::ByteSequenceLength { .. }
                ) && let Some(res) = op.result.scalar_ref()
                {
                    lengths.push(res.id);
                }
            }
        }
        assert!(
            lengths.len() >= 2,
            "expected measurements for both left and right"
        );
        let sibling_len = lengths[0];
        let mut changed = false;
        for block in &mut tampered.machines[0].blocks {
            for op in &mut block.operations {
                if let terminal_psi::OperationKind::ByteSequenceRead { length, .. } = &mut op.kind
                    && *length != sibling_len
                {
                    *length = sibling_len;
                    changed = true;
                }
            }
        }
        assert!(changed);
        terminal_codec::EvidenceSealValidator::new(&tampered, &seals)
            .validate_all()
            .expect_err("sibling view length must fail receiving-host seal validation");
    }

    // Tamper 3: alter the fixed-array extent from 4 to 2 while keeping the old seal.
    {
        let mut tampered = module.clone();
        let mut changed = false;
        for decl in &mut tampered.types.structural_types {
            if let terminal_psi::StructuralTypeShape::FixedArray {
                length: terminal_psi::ArrayExtent::Literal(extent),
                ..
            } = &mut decl.shape
            {
                *extent = 2;
                changed = true;
            }
        }
        assert!(changed);
        terminal_codec::EvidenceSealValidator::new(&tampered, &seals)
            .validate_all()
            .expect_err("altered fixed-array extent must fail receiving-host seal validation");
    }
}

#[test]
fn sealed_native_borrow_headers_require_the_exact_typed_declaration_and_unsafe_reach() {
    use language_core::sealed_intrinsics::NativeBorrow;
    use source_admission::SourceOrigin;
    const SOURCE: &str = include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../../../../../../source/library/core/memory/unsafe.omg"
    ));
    let mut program = typed_at(SOURCE, "memory/unsafe.omg", SourceOrigin::Toolchain)
        .expect("the Core native borrow declarations resolve and type");
    let machines = [
        ("borrow_at", NativeBorrow::SharedAt),
        ("borrow_mutable_at", NativeBorrow::MutableAt),
        ("upgrade_mutability", NativeBorrow::Upgrade),
        ("borrow_slice_at", NativeBorrow::SharedSliceAt),
        ("borrow_slice_mut_at", NativeBorrow::MutableSliceAt),
    ]
    .map(|(name, operation)| {
        let machine = program
            .machines()
            .iter()
            .find(|machine| machine.name.as_str() == name)
            .unwrap();
        let (actual, schema) = program
            .compiler_primitive_schema(machine.symbol)
            .unwrap_or_else(|error| {
                panic!(
                    "{name}: {error:?}; row={:?}; shape={machine:#?}",
                    program
                        .service_reach_rows
                        .services(machine.service_reach_row)
                )
            })
            .expect("genuine native borrow identity");
        assert_eq!(actual, CompilerPrimitive::NativeBorrow(operation));
        assert!(program.type_identity_text(schema).is_some());
        (machine.symbol, machine.service_reach_row)
    });
    let mutable = machines[1].0;
    let index = program
        .machines()
        .iter()
        .position(|machine| machine.symbol == mutable)
        .unwrap();
    program.machine_mut(index).service_reach_row = machines[0].1;
    assert!(
        program.compiler_primitive_schema(mutable).is_err(),
        "removing write reach must lose compiler supply"
    );
    assert!(typed_at(SOURCE, "memory/unsafe.omg", SourceOrigin::User).is_err());
    assert!(
        typed_at(
            &format!("{SOURCE}\n// edited"),
            "memory/unsafe.omg",
            SourceOrigin::Toolchain
        )
        .is_err()
    );
}

fn native_borrow_trees(text: &str) -> crate::source_state::TypedTrees {
    crate::tests::build_purpose::frontier_with_core(
        text,
        "machine build_entry() {}",
        source_provenance::DependencyScope::Product,
        &[(
            "memory/unsafe.omg",
            "native",
            include_str!(concat!(
                env!("CARGO_MANIFEST_DIR"),
                "/../../../../../../../source/library/core/memory/unsafe.omg"
            )),
        )],
    )
}

fn lowered_native_borrow(
    text: &str,
) -> terminal_check_tables::Checked<terminal_check_tables::program::Elaboration> {
    let typed = crate::prepare_fixture(native_borrow_trees(text));
    let main = crate::tests::build_purpose::symbol(typed.trees(), "main");
    let lowered = crate::lowering::prepare_compilation(
        &typed,
        crate::tests::build_purpose::roster(
            &[main],
            &[Some(crate::tests::build_purpose::package())],
            source_provenance::DependencyScope::Product,
        ),
        terminal_codec::TerminalPublication::Invocation,
    )
    .unwrap();
    let terminal_check_tables::TerminalCompilation::Prepared(compilation) = lowered.program else {
        panic!(
            "native borrow application failed formation: {:?}",
            lowered.program
        );
    };
    compilation.closure
}

#[test]
fn upgrading_a_shared_slice_lowers_the_existing_descriptor_with_its_geometry() {
    use terminal_psi::StructuralAccess::{MutableBorrow, SharedBorrow};
    for element in ["u8", "u32"] {
        let text = format!(
            r#"use {{omega}}/language/core/memory/unsafe.omg as native;
machine main(input: @[{element}]) {{
    let writable: @mutable [{element}] = |native|::upgrade_mutability::<[{element}]>(input);
}}
"#
        );
        let module = lowered_native_borrow(&text).unwrap().module;
        let upgrades = module
            .machines
            .iter()
            .flat_map(|machine| {
                machine.operations().filter_map(move |operation| {
                    let terminal_psi::OperationKind::UpgradeMutability { source } = &operation.kind
                    else {
                        return None;
                    };
                    Some((machine, source, operation.result.as_structural().unwrap()))
                })
            })
            .collect::<Vec<_>>();
        let [(machine, source, result)] = upgrades.as_slice() else {
            panic!("expected one descriptor upgrade for [{element}]");
        };
        assert!(source.path.is_empty());
        assert_eq!(source.access, SharedBorrow);
        let input = module
            .structural_type(machine.structural_place_type(source.place).unwrap())
            .unwrap();
        let output = module.structural_type(result.structural_type).unwrap();
        assert!(input.shape.is_view_descriptor());
        assert_eq!(
            terminal_semantics::stored_reference_access(&output.shape),
            Some(MutableBorrow)
        );
        assert!(terminal_semantics::mutability_upgrade_shapes_match(
            &input.shape,
            Some(source.access),
            &output.shape
        ));
    }
}

#[test]
fn a_returned_upgraded_slice_keeps_its_callers_window() {
    let program = native_borrow_trees(
        r#"use {omega}/language/core/memory/unsafe.omg as native;

machine upgraded(shared: @[u32]) -> @mutable [u32] {
    |native|::upgrade_mutability::<[u32]>(shared)
}
machine mark(window: @mutable [u32]) crashes? Trap {
    transition window.length == 2u64 { true -> store(window), false -> wrong() }
    machine store(window: @mutable [u32])
    requires window.length == 2u64
    {
        window[0u64] = 65538u32;
        window[1u64] = 131075u32;
    }
    machine wrong() crashes? Trap { crash Trap; }
}
machine main() crashes? Trap {
    mutable items: [u32; 4] = [11u32, 23u32, 47u32, 59u32];
    let writable: @mutable [u32] = upgraded(@items[1..3]);
    mark(writable);
    transition items[0u64] == 11u32 && items[1u64] == 65538u32
        && items[2u64] == 131075u32 && items[3u64] == 59u32 {
        true -> done(), false -> wrong()
    }
    machine done() {}
    machine wrong() crashes? Trap { crash Trap; }
}
"#,
    );
    let mut verdicts = judge_observed(&program);
    let Ok(crate::RouteVerdict::Accepted(accepted)) = verdicts.remove(0) else {
        panic!("returned upgrade did not retain its caller's window");
    };
    execute_observed(accepted, None);
}

#[test]
fn an_upgraded_slice_still_conflicts_with_other_live_views_of_its_window() {
    let common = r#"use {omega}/language/core/memory/unsafe.omg as native;
machine use_both(a: @mutable [u32], b: @[u32]) {}
"#;
    for application in [
        r#"machine main() {
    mutable cells: [u32; 4] = [1u32, 2u32, 3u32, 4u32];
    let shared: @[u32] = @cells[1..3];
    let alias: @[u32] = @cells[1..3];
    let writable: @mutable [u32] = |native|::upgrade_mutability::<[u32]>(shared);
    use_both(writable, alias);
}"#,
        r#"machine main() {
    mutable cells: [u32; 4] = [1u32, 2u32, 3u32, 4u32];
    forward(@cells[1..3]);
}
machine forward(shared: @[u32]) {
    let writable: @mutable [u32] = |native|::upgrade_mutability::<[u32]>(shared);
    use_both(writable, shared);
}"#,
    ] {
        let verdicts = judge_observed(&native_borrow_trees(&format!("{common}{application}")));
        assert!(verdicts.iter().any(|verdict| matches!(verdict,
            Ok(crate::RouteVerdict::Rejected { conflicts, .. })
                // The upgraded view is exclusive and the other view shared:
                // the checker refuses either when it lends both at once or
                // when the shared view is read while the exclusive is live.
                if conflicts.iter().any(|row| matches!(row.conflict,
                    crate::LoanConflict::ExclusiveAndShared | crate::LoanConflict::ObserveWhileExclusive))
                    && conflicts.iter().all(|row| row.conflict != crate::LoanConflict::ReleaseBeforeChildren)
        )), "{verdicts:?}");
    }
}

#[test]
fn a_returned_upgrade_borrows_the_payload_of_its_original_record_field() {
    let source = r#"
use {omega}/language/core/memory/unsafe.omg as native;
data Window<'a> { cells: @'a [u32]; stamp: u8; }
machine upgraded<'a>(holder: @Window<'a>) -> @'a mutable [u32] {
    |native|::upgrade_mutability::<[u32]>(holder.cells)
}
machine use_window(result: @mutable [u32]) {}
machine use_both(result: @mutable [u32], other: @[u32]) {}
machine forward<'a>(cells: @'a [u32]) {
    mutable holder: Window<'a> = Window { cells: cells, stamp: 0u8 };
    let result: @mutable [u32] = upgraded(@holder);
    holder.stamp = 1u8;
    use_window(result);
}
machine main() {
    mutable cells: [u32; 4] = [3u32, 5u32, 7u32, 11u32];
    forward(@cells[1..3]);
}
"#;
    let verdicts = judge_observed(&native_borrow_trees(source));
    assert!(
        matches!(verdicts.as_slice(), [Ok(crate::RouteVerdict::Accepted(_))]),
        "{verdicts:?}"
    );

    let aliased = source.replace("use_window(result);", "use_both(result, holder.cells);");
    let verdicts = judge_observed(&native_borrow_trees(&aliased));
    assert!(
        matches!(verdicts.as_slice(), [Ok(crate::RouteVerdict::Rejected { conflicts, .. })]
        if conflicts.iter().any(|row| row.conflict == crate::LoanConflict::ObserveWhileExclusive)),
        "{verdicts:?}"
    );
}

#[test]
fn a_bare_address_cannot_supply_the_length_of_a_slice() {
    let fixed = native_borrow_trees(
        r#"use {omega}/language/core/memory/unsafe.omg as native;
machine main(location: address) -> @[u8; 4] { |native|::borrow_at::<[u8; 4]>(location) }"#,
    );
    assert!(matches!(
        judge_observed(&fixed).as_slice(),
        [Ok(crate::RouteVerdict::Accepted(_))]
    ));
    for (operation, access) in [("borrow_at", "@"), ("borrow_mutable_at", "@mutable ")] {
        let source = format!(
            r#"use {{omega}}/language/core/memory/unsafe.omg as native;
machine main(location: address) {{ let view: {access}[u8] = |native|::{operation}::<[u8]>(location); }}"#
        );
        let refusal = lowered_native_borrow(&source).unwrap_err();
        assert!(
            refusal
                .detail
                .contains("a raw address supplies no slice length"),
            "{refusal:?}"
        );
    }
}

#[test]
fn native_borrow_rejects_address_that_may_refer_to_expired_storage() {
    let positive = native_borrow_trees(
        r#"use {omega}/language/core/memory/unsafe.omg as native;
machine main(flag: bool) -> u8 {
    let first: [u8; 4] = [1u8, 2u8, 3u8, 4u8];
    let second: [u8; 4] = [5u8, 6u8, 7u8, 8u8];
    let location: address = match flag {
        true -> address_of(@first),
        false -> address_of(@second),
    };
    let view: @[u8; 4] = |native|::borrow_at::<[u8; 4]>(location);
    view[0]
}"#,
    );
    let positive_verdicts = judge_observed(&positive);
    assert!(
        positive_verdicts
            .iter()
            .all(|v| matches!(v, Ok(crate::RouteVerdict::Accepted(_)))),
        "live joined addresses must be accepted: {positive_verdicts:?}"
    );

    let negative = native_borrow_trees(
        r#"use {omega}/language/core/memory/unsafe.omg as native;
machine expired() -> address {
    let dead: [u8; 4] = [5u8, 6u8, 7u8, 8u8];
    address_of(@dead)
}
machine main(flag: bool) -> u8 {
    let live: [u8; 4] = [1u8, 2u8, 3u8, 4u8];
    let location: address = match flag {
        true -> address_of(@live),
        false -> expired(),
    };
    let view: @[u8; 4] = |native|::borrow_at::<[u8; 4]>(location);
    view[0]
}"#,
    );
    let negative_verdicts = judge_observed(&negative);
    assert!(
        negative_verdicts.iter().any(|v| matches!(
            v,
            Ok(crate::RouteVerdict::Rejected { violations, .. })
                if violations.iter().any(|row| row.statement.contains(
                    "a native address may refer to storage owned by a machine that already returned"
                ))
        )),
        "joined live/expired address must reject as a rule violation, not fallback: {negative_verdicts:?}"
    );
}

#[test]
fn installation_reach_recovers_an_upgrades_core_service_and_parent_from_psi() {
    use language_core::core_vocabulary::UnsafeAtom::BorrowMutabilityUpgrade;
    let typed = native_borrow_trees(
        r#"use {omega}/language/core/memory/unsafe.omg as native;
machine main(byte: @u8) {
    let writable: @mutable u8 = |native|::upgrade_mutability::<u8>(byte);
    $writable = 1u8;
}"#,
    );
    let Ok(crate::RouteVerdict::Accepted(accepted)) = judge_observed(&typed).remove(0) else {
        panic!("upgrading a borrowed formal must produce a checked module");
    };
    let mut module = accepted.elaboration.module;
    let child = module
        .core_unsafe_service(BorrowMutabilityUpgrade)
        .unwrap()
        .clone();
    let [parent] = child.parents.as_slice() else {
        panic!("one Unsafe parent");
    };
    let terminal_psi::TargetMachineCallable::Machine(entry) = module.entry.unwrap() else {
        panic!("machine entry");
    };
    let recovered = terminal_semantics::synchronous_calls::call_analyses(&module)
        .unwrap()
        .calls()
        .service_reach_from(entry, &[])
        .unwrap();
    assert_eq!(recovered.concrete, [*parent, child.id]);
    let slot = module
        .interfaces
        .services
        .iter_mut()
        .find(|row| row.id == child.id)
        .unwrap();
    slot.parents.clear();
    assert!(
        module.core_unsafe_service(BorrowMutabilityUpgrade).is_err(),
        "a copied child without the authentic parent cannot supply the capability"
    );
}

#[test]
fn real_byte_observation_headers_publish_complete_terminating_schemas() {
    const SOURCE: &str = include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../../../../../../source/library/core/collections/byte_observation.omg"
    ));
    use language_core::byte_predicates::ByteSequencePredicate;
    use language_core::sealed_intrinsics::ByteWordAccessPrimitive;
    let program = typed_at(
        SOURCE,
        "collections/byte_observation.omg",
        source_admission::SourceOrigin::Toolchain,
    )
    .expect("the real observation source must resolve and type");
    use ByteSequencePredicate::{AsciiOnly, NoNul, NonEmpty, ValidUtf8};
    use ByteWordAccessPrimitive::{LoadU32Le, LoadU64Le, StoreU32Le, StoreU64Le};
    use CompilerPrimitive::{ByteObservation, ByteWordAccess};

    let expected = [
        ("valid_utf8", ByteObservation(ValidUtf8)),
        ("no_nul", ByteObservation(NoNul)),
        ("ascii_only", ByteObservation(AsciiOnly)),
        ("non_empty", ByteObservation(NonEmpty)),
        ("load_u32_le", ByteWordAccess(LoadU32Le)),
        ("load_u64_le", ByteWordAccess(LoadU64Le)),
        ("store_u32_le", ByteWordAccess(StoreU32Le)),
        ("store_u64_le", ByteWordAccess(StoreU64Le)),
    ];
    assert_eq!(program.machines().len(), expected.len());
    for (name, expected_operation) in expected {
        let machine = program
            .machines()
            .iter()
            .find(|machine| machine.name.as_str() == name)
            .unwrap();
        let (operation, identity) = program
            .compiler_primitive_schema(machine.symbol)
            .expect("the complete promise must normalize")
            .expect("exact compiler custody");
        assert_eq!(operation, expected_operation, "{name}");
        assert_eq!(machine.lifetime_parameters.len(), 1);
        assert!(
            machine
                .termination_plan
                .interface
                .published()
                .is_some_and(|guarantee| guarantee.promises_termination())
        );
        assert!(program.type_identity_text(identity).is_some());
    }
}

#[test]
fn a_copied_or_locally_edited_generic_catalog_cannot_supply_primitives() {
    let edited = format!("{INDEXING}\n// local edit\n");
    let arbitrary_bodyless = r#"
public machine [] custom_read<'backing, Element [copy]>(
    items: @'backing [Element], index: u64
) -> Element
reaches none
requires index < items.length;
"#;
    for (text, origin) in [
        (INDEXING, source_admission::SourceOrigin::User),
        (edited.as_str(), source_admission::SourceOrigin::Toolchain),
        (arbitrary_bodyless, source_admission::SourceOrigin::User),
    ] {
        let errors = typed(text, origin)
            .expect_err("a copied or arbitrary bodyless signature supplies no catalog authority");
        assert!(
            errors
                .iter()
                .any(|error| error.message.contains("has no body")
                    || error.message.contains("sealed toolchain")),
            "{errors:?}"
        );
    }
}

#[test]
fn returned_fields_and_collection_measures_keep_their_exact_roles() {
    use crate::source_state::expression::{CollectionMeasure, ExpressionNode, MemberSelection};
    let program = typed(
        r#"
data Counter { length: u64 }
machine counter() -> Counter ensures result.length == 3 { Counter { length: 3 } }
machine same<'backing>(items: @'backing [u8]) -> @'backing [u8]
ensures result.length == items.length { items }
"#,
        source_admission::SourceOrigin::User,
    )
    .unwrap();
    let field = program
        .data_definitions()
        .iter()
        .flat_map(|definition| program.data_member_fields(program.data_members(definition)))
        .find(|field| field.name.as_str() == "length")
        .unwrap()
        .symbol;
    let result_members = program
        .expression_table
        .expression_entries()
        .filter_map(|(_, node)| {
            let ExpressionNode::Member(member) = node else {
                return None;
            };
            program
                .expression_table
                .names_reserved_result(member.receiver)
                .then_some(member.selection)
        })
        .collect::<Vec<_>>();
    assert_eq!(
        result_members,
        [
            MemberSelection::Field(field),
            MemberSelection::CollectionMeasure(CollectionMeasure::Length)
        ]
    );
}

#[test]
fn copied_or_edited_byte_observation_headers_cannot_acquire_catalog_supply() {
    const SOURCE: &str = include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../../../../../../source/library/core/collections/byte_observation.omg"
    ));
    let edited = SOURCE.replace("reaches none", "reaches none\nsuspends?");
    for (source, origin) in [
        (SOURCE, source_admission::SourceOrigin::User),
        (edited.as_str(), source_admission::SourceOrigin::Toolchain),
    ] {
        assert!(
            typed_at(source, "collections/byte_observation.omg", origin).is_err(),
            "a copied or changed header cannot nominate compiler supply"
        );
    }
}

fn observed_typed(text: &str) -> crate::source_state::TypedTrees {
    crate::tests::build_purpose::frontier_with_core(
        text,
        "machine build_entry() {}",
        source_provenance::DependencyScope::Product,
        &[(
            "collections/byte_observation.omg",
            "byte_observation",
            include_str!(concat!(
                env!("CARGO_MANIFEST_DIR"),
                "/../../../../../../../source/library/core/collections/byte_observation.omg"
            )),
        )],
    )
}

fn judge_observed(
    typed: &crate::source_state::TypedTrees,
) -> Vec<Result<crate::RouteVerdict, crate::CompilationRefusal>> {
    let typed = &crate::prepare_fixture(typed.clone());
    let entry = crate::tests::build_purpose::symbol(typed.trees(), "main");
    crate::judge_compilation(
        crate::lowering::prepare_compilation(
            typed,
            crate::tests::build_purpose::roster(
                &[entry],
                &[Some(crate::tests::build_purpose::package())],
                source_provenance::DependencyScope::Product,
            ),
            terminal_codec::TerminalPublication::Invocation,
        )
        .expect("fixture must lower to checker input")
        .program,
    )
}

fn observed_program(text: &str) -> Vec<Result<crate::RouteVerdict, crate::CompilationRefusal>> {
    judge_observed(&observed_typed(text))
}

fn execute_observed(accepted: Box<crate::AcceptedClosure>, target: Option<&str>) {
    let publication = accepted
        .publish_invocation()
        .expect("ordinary receiving validation");
    let code = publication.artifact.view();
    let program = terminal_interpreter::TerminalProgram::borrow(code).unwrap();
    let supplies = target.map(|name| {
        let context = terminal_interpreter::terminal_target_context(code, name);
        program
            .admit_runtime_supplies(terminal_interpreter::TerminalRuntimeSupplyRequest {
                target_machines: Some(&context),
                entry: None,
                installation: None,
                host_imports: &[],
                external_completions: &[],
                target_layouts: None,
                native_code_layouts: None,
                x86_flags: None,
                memory_ordering: None,
            })
            .unwrap()
    });
    let mut instance = program
        .instantiate(terminal_interpreter::TerminalInstantiation {
            installation: supplies.as_ref(),
            ..Default::default()
        })
        .unwrap();
    assert_eq!(
        instance
            .invoke(&mut terminal_work::WorkMeter::with_budget(100_000))
            .unwrap(),
        terminal_interpreter::TerminalExecutionStatus::Complete(
            terminal_interpreter::TerminalExecutionResult::Unit
        )
    );
}

const CACHE_MEMORY: &str = include_str!(concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/../../../../../../../source/library/core/hardware/cache_memory.omg"
));

#[test]
fn streaming_store_is_a_checked_replacement_and_writes_all_bytes_in_psi() {
    let typed = crate::tests::build_purpose::frontier_with_core(
        r#"
use {omega}/language/core/hardware/cache_memory.omg as hints;

machine main() crashes? Trap {
    let input: [u8; 16] = [
        255u8, 126u8, 13u8, 45u8, 221u8, 98u8, 155u8, 27u8,
        31u8, 210u8, 57u8, 88u8, 67u8, 19u8, 10u8, 128u8
    ];
    mutable output: [u8; 16] = [
        0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8,
        0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8
    ];
    |hints|::store_stream_u8x16(@mutable output, @input);
    transition
        output[0] == 255u8 && output[1] == 126u8 && output[2] == 13u8 && output[3] == 45u8 &&
        output[4] == 221u8 && output[5] == 98u8 && output[6] == 155u8 && output[7] == 27u8 &&
        output[8] == 31u8 && output[9] == 210u8 && output[10] == 57u8 && output[11] == 88u8 &&
        output[12] == 67u8 && output[13] == 19u8 && output[14] == 10u8 && output[15] == 128u8
    { true -> done(), false -> wrong() }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}
"#,
        "machine build_entry() {}",
        source_provenance::DependencyScope::Product,
        &[("hardware/cache_memory.omg", "hints", CACHE_MEMORY)],
    );
    let verdicts = judge_observed(&typed);
    assert!(!verdicts.is_empty());
    for verdict in verdicts {
        let Ok(crate::RouteVerdict::Accepted(accepted)) = verdict else {
            panic!("streaming store must pass the checker: {verdict:?}");
        };
        assert!(accepted.elaboration.module.operations().any(|operation| {
            matches!(
                operation.kind,
                terminal_psi::OperationKind::StoreStructuralField {
                    streaming: true,
                    ..
                }
            )
        }));
        execute_observed(accepted, Some("linux_x86_64"));
    }
}

const PACKED_INTEGER: &str = include_str!(concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/../../../../../../../source/library/core/hardware/assembly_packed_integer.omg"
));

#[test]
fn packed_add_requires_the_exact_core_declaration() {
    let path = "hardware/assembly_packed_integer.omg";
    let program = typed_at(
        PACKED_INTEGER,
        path,
        source_admission::SourceOrigin::Toolchain,
    )
    .unwrap();
    let declaration = &program.machines()[0];
    let (primitive, _) = program
        .compiler_primitive_schema(declaration.symbol)
        .unwrap()
        .unwrap();
    assert_eq!(
        primitive,
        CompilerPrimitive::PackedInteger(
            language_core::sealed_intrinsics::PackedIntegerPrimitive::WrappingAddI16x8
        )
    );
    assert!(typed_at(PACKED_INTEGER, path, source_admission::SourceOrigin::User).is_err());
    let short = PACKED_INTEGER.replace("[i16; 8]", "[i16; 7]");
    assert!(typed_at(&short, path, source_admission::SourceOrigin::Toolchain).is_err());
}

#[test]
fn packed_add_reads_both_inputs_and_establishes_an_owned_array() {
    let typed = crate::tests::build_purpose::frontier_with_core(
        r#"
machine main() crashes? Trap {
    let a: [i16; 8] = [32767i16, -32768i16, 1i16, 2i16, 3i16, 4i16, 5i16, 6i16];
    let b: [i16; 8] = [1i16, -1i16, 0i16, 0i16, 0i16, 0i16, 0i16, 2i16];
    mutable c: [i16; 8];
    add(@write c, @a, @b);
    transition c[0] == -32768i16 && c[1] == 32767i16 && c[7] == 8i16 {
        true -> done(), false -> wrong()
    }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
    asm machine add(dst: @write [i16; 8], a: @[i16; 8], b: @[i16; 8]) {
        vpaddw $dst, a, b;
        ret;
    }
}"#,
        "machine build_entry() {}",
        source_provenance::DependencyScope::Product,
        &[(
            "hardware/assembly_packed_integer.omg",
            "assembly_packed_integer",
            PACKED_INTEGER,
        )],
    );
    let verdicts = judge_observed(&typed);
    assert!(!verdicts.is_empty());
    for verdict in verdicts {
        let Ok(crate::RouteVerdict::Accepted(accepted)) = verdict else {
            panic!("packed arithmetic must pass the checker: {verdict:?}")
        };
        assert!(
            accepted
                .elaboration
                .module
                .operations()
                .any(|operation| matches!(
                    operation.kind,
                    terminal_psi::OperationKind::PackedIntegerBinary { .. }
                ))
        );
        execute_observed(accepted, Some("linux_x86_64"));
    }
}

#[test]
fn packed_integer_instruction_contracts_lower_check_and_execute_on_psi() {
    let typed = crate::tests::build_purpose::frontier_with_core(
        r#"
asm machine shift<const Count: u64>(dst: @write [i16; 8], x: @[i16; 8])
requires Count < 16u64 {
    vpsraw $dst, x, Count;
    ret;
}

asm machine sum(dst: @write [i16; 8], a: @[i16; 8], b: @[i16; 8]) { vpaddw $dst, a, b; ret; }
asm machine difference(dst: @write [i16; 8], a: @[i16; 8], b: @[i16; 8]) { vpsubw $dst, a, b; ret; }
asm machine shuffle(dst: @write [i16; 8], a: @[i16; 8], b: @[i16; 8]) { vpunpcklwd $dst, a, b; ret; }
asm machine widen(dst: @write [i16; 8], a: @[u8; 8]) crashes? Trap { vpmovzxbw $dst, a; ret; }
asm machine narrow(dst: @write [u8; 8], a: @[i16; 8]) { vpackuswb $dst, a; ret; }
asm machine load_quad(dst: @write [i16; 8], a: @[i16; 4]) { vmovq $dst, a; ret; }

machine shift_wrapper<const Count: u64>(x: @[i16; 8]) -> [i16; 8]
requires Count < 16u64 {
    mutable shifted: [i16; 8];
    shift::<Count>(@write shifted, x);
    shifted
}

machine main() crashes? Trap {
    let a: [i16; 8] = [32767i16, -32768i16, -65i16, 128i16, 10i16, 20i16, 30i16, -40i16];
    let b: [i16; 8] = [1i16, 1i16, 0i16, 0i16, 3i16, 4i16, 5i16, 6i16];
    mutable added: [i16; 8];
    mutable subbed: [i16; 8];
    sum(@write added, @a, @b);
    difference(@write subbed, @added, @b);
    let shifted: [i16; 8] = shift_wrapper::<1>(@subbed);
    let bytes_in: [u8; 8] = [0u8, 128u8, 255u8, 1u8, 2u8, 3u8, 4u8, 5u8];
    let to_clip: [i16; 8] = [-1i16, 0i16, 127i16, 255i16, 256i16, 32767i16, -32768i16, 42i16];
    let quad_in: [i16; 4] = [-10i16, 20i16, 300i16, -400i16];
    mutable shuffled: [i16; 8];
    mutable widened: [i16; 8];
    mutable narrowed: [u8; 8];
    mutable quad_loaded: [i16; 8];
    shuffle(@write shuffled, @shifted, @b);
    widen(@write widened, @bytes_in);
    narrow(@write narrowed, @to_clip);
    load_quad(@write quad_loaded, @quad_in);
    transition subbed[0] == 32767i16 && subbed[1] == -32768i16
        && shifted[2] == -33i16 && shifted[3] == 64i16
        && shuffled[0] == 16383i16 && shuffled[1] == 1i16 && shuffled[2] == -16384i16 && shuffled[3] == 1i16
        && widened[1] == 128i16 && widened[2] == 255i16
        && narrowed[0] == 0u8 && narrowed[2] == 127u8 && narrowed[4] == 255u8 && narrowed[6] == 0u8 && narrowed[7] == 42u8
        && quad_loaded[0] == -10i16 && quad_loaded[3] == -400i16 && quad_loaded[4] == 0i16 && quad_loaded[7] == 0i16
    {
        true -> done(),
        false -> wrong()
    }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}"#,
        "machine build_entry() {}",
        source_provenance::DependencyScope::Product,
        &[(
            "hardware/assembly_packed_integer.omg",
            "assembly_packed_integer",
            PACKED_INTEGER,
        )],
    );
    let verdicts = judge_observed(&typed);
    assert!(!verdicts.is_empty());
    let mut executed = 0usize;
    for verdict in verdicts {
        let Ok(crate::RouteVerdict::Accepted(accepted)) = verdict else {
            panic!("the packed instruction contracts must pass the checker: {verdict:?}")
        };
        if accepted.elaboration.generic_binders.is_empty()
            && accepted.elaboration.requirements.is_empty()
            && accepted
                .elaboration
                .value_parameters
                .iter()
                .all(|(_, count)| *count == 0)
        {
            execute_observed(accepted, Some("linux_x86_64"));
            executed += 1;
        } else {
            assert!(matches!(
                accepted.publish_invocation(),
                Err(crate::PublicationError::GenericCheckForm(_))
            ));
        }
    }
    assert!(executed > 0, "main executable route must publish and run");
}

#[test]
fn selected_byte_observation_executes_the_existing_operation_and_proves_equivalence() {
    let verdicts = observed_program(
        r#"
use {omega}/language/core/collections/byte_observation.omg;
public machine checked<'input>(bytes: @'input [u8]) -> bool
reaches none
ensures result == |byte_observation|::ascii_only(bytes)
{ |byte_observation|::ascii_only(bytes) }
machine main() crashes? Trap {
    let valid: bool = checked("Room A1");
    let invalid: bool = checked("é");
    transition valid && !invalid { true -> {}, false -> bad() }
    machine bad() crashes? Trap { crash Trap; }
}
"#,
    );
    assert!(!verdicts.is_empty(), "the entry needs a checker verdict");
    for verdict in verdicts {
        let Ok(crate::RouteVerdict::Accepted(accepted)) = verdict else {
            panic!(
                "an authenticated observation and its ordinary equivalence must be checked: {verdict:?}"
            );
        };
        let module = &accepted.elaboration.module;
        assert!(module.operations().any(|operation| matches!(
            operation.kind,
            terminal_psi::OperationKind::ByteSequencePredicate { .. }
        )));
        execute_observed(accepted, None);
    }
}

#[test]
fn a_constant_byte_wrapper_cannot_claim_the_observers_equivalence() {
    for result in ["true", "false"] {
        let source = format!(
            r#"use {{omega}}/language/core/collections/byte_observation.omg;

public machine checked<'input>(bytes: @'input [u8]) -> bool
reaches none
ensures result == |byte_observation|::ascii_only(bytes)
{{ {result} }}
machine main() {{ let valid: bool = checked("Room A1"); }}
"#
        );
        let verdicts = observed_program(&source);
        assert!(!verdicts.is_empty(), "the entry needs a checker verdict");
        for verdict in verdicts {
            // A symbolic byte predicate can leave the guarantee unproved.
            // Pin that authored guarantee, including an incomplete derivation.
            let unproved = match verdict {
                Ok(crate::RouteVerdict::Incomplete(unproved)) => unproved,
                Ok(crate::RouteVerdict::Rejected {
                    formations,
                    violations,
                    unproved,
                    unestablished,
                    conflicts,
                    exceeded,
                }) => {
                    assert!(formations.is_empty() && violations.is_empty());
                    assert!(
                        unestablished.is_empty() && conflicts.is_empty() && exceeded.is_empty()
                    );
                    unproved
                }
                other => panic!("a constant must not publish the equivalence: {other:?}"),
            };
            assert!(!unproved.is_empty());
            assert!(
                unproved.iter().all(|failure| {
                    matches!(
                        failure.kind,
                        terminal_check_tables::obligations::ObligationKind::NormalGuarantee { .. }
                    ) && failure
                        .statement
                        .contains("result == |byte_observation|::ascii_only(bytes)")
                }),
                "{unproved:?}"
            );
        }
    }
}

#[test]
fn authenticated_byte_calls_still_require_their_complete_actual_header() {
    for mutation in 0..5 {
        let mut typed = observed_typed(
            r#"use {omega}/language/core/collections/byte_observation.omg;

machine main() { let valid: bool = |byte_observation|::ascii_only("Room A1"); }
"#,
        );
        let index = typed
            .machines()
            .iter()
            .position(|machine| machine.name.as_str() == "ascii_only")
            .unwrap();
        let symbol = typed.machines()[index].symbol;
        // Keep the exact authenticated source, symbol and signature types.
        // These are different actual headers, not copied catalog spellings.
        match mutation {
            0 => typed.machine_mut(index).is_public = false,
            1 => typed.machine_mut(index).admitted_same_stack_bytes = 1,
            2 => typed
                .machine_mut(index)
                .lifetime_parameters
                .push(crate::source_state::name::Identifier::generated("extra")),
            3 => {
                let foreign = typed
                    .machines()
                    .iter()
                    .find(|machine| machine.name.as_str() == "valid_utf8")
                    .unwrap()
                    .symbol;
                let machine = typed.machine_by_symbol(symbol).unwrap();
                let Some([entry]) = typed.machine_states(machine).as_array() else {
                    panic!("one actual entry");
                };
                let reference = typed.state_parameters(entry)[0].type_reference;
                typed
                    .type_reference_table
                    .retain_operand_lifetimes(
                        reference,
                        [
                            crate::source_state::type_identity::LifetimeParameterIdentity {
                                declaration: foreign,
                                ordinal: 0,
                            },
                        ],
                    )
                    .unwrap();
            }
            4 => {
                typed.machine_mut(index).name =
                    crate::source_state::name::Identifier::generated("valid_utf8")
            }
            _ => unreachable!(),
        }
        assert!(typed.compiler_primitive_schema(symbol).is_err());
        let verdicts = judge_observed(&typed);
        assert!(
            verdicts
                .iter()
                .any(|verdict| !matches!(verdict, Ok(crate::RouteVerdict::Accepted(_)))),
            "catalog custody must not erase actual header differences: {verdicts:?}"
        );
    }
}

#[test]
fn byte_domains_form_an_explicit_shared_whole_observation_of_self() {
    for (argument, accepted) in [("@self[..]", true), ("self", false)] {
        let text = format!(
            r#"use {{omega}}/language/core/collections/byte_observation.omg;

domain [u8; 2]::Ascii requires |byte_observation|::ascii_only({argument});
data Holder {{ bytes: [u8; 2] in Ascii; }}
machine main() {{ let plain: [u8; 2] = [65u8, 66u8]; let holder: Holder = Holder {{ bytes: plain as +Ascii }}; }}
"#
        );
        let verdicts = observed_program(&text);
        assert_eq!(
            verdicts
                .iter()
                .all(|verdict| matches!(verdict, Ok(crate::RouteVerdict::Accepted(_)))),
            accepted,
            "a logical subject grants no implicit loan: {argument}: {verdicts:?}"
        );
    }
}

#[test]
fn a_utf8_array_element_write_must_preserve_the_whole_sequence() {
    // Both starting arrays are UTF-8. The identical write keeps AB valid,
    // but turns C3 A9 into 41 A9, whose continuation byte has no lead.
    let positive_source = r#"use {omega}/language/core/collections/byte_observation.omg;

domain [u8; 2]::Utf8 requires |byte_observation|::valid_utf8(@self[..]);
machine main() crashes? Trap {
    let plain: [u8; 2] = [65u8, 66u8];
    mutable bytes: [u8; 2] in Utf8 = plain as +Utf8;
    (@mutable bytes as -Utf8)[0] = 65u8;
    let valid: bool = |byte_observation|::valid_utf8((@bytes as -Utf8)[..]);
    transition valid { true -> {}, false -> bad() }
    machine bad() crashes? Trap { crash Trap; }
}
"#;
    let negative_source = positive_source.replace("[65u8, 66u8]", "[195u8, 169u8]");
    assert_ne!(negative_source, positive_source);
    let mut positive = judge_observed(&observed_typed(positive_source));
    let mut negative = judge_observed(&observed_typed(&negative_source));
    // Record both actual verdicts before either assertion, so an unserved
    // cast or observation is visible rather than counted as a store refusal.
    for (label, verdicts) in [("positive", &positive), ("negative", &negative)] {
        for verdict in verdicts {
            if matches!(verdict, Ok(crate::RouteVerdict::Accepted(_))) {
                eprintln!("UTF-8 store {label}: accepted");
            } else {
                eprintln!("UTF-8 store {label}: {verdict:?}");
            }
        }
    }
    assert_eq!(positive.len(), 1, "one ordinary positive entry verdict");
    assert_eq!(negative.len(), 1, "one ordinary negative entry verdict");
    let accepted = match positive.remove(0) {
        Ok(crate::RouteVerdict::Accepted(accepted)) => accepted,
        other => panic!("the same write over an ASCII UTF-8 array must check: {other:?}"),
    };
    execute_observed(accepted, None);
    match negative.remove(0) {
        Ok(crate::RouteVerdict::Rejected {
            formations,
            violations,
            unproved,
            unestablished,
            conflicts,
            exceeded,
        }) => {
            assert!(formations.is_empty() && violations.is_empty());
            assert!(unestablished.is_empty() && conflicts.is_empty() && exceeded.is_empty());
            assert_eq!(unproved.len(), 1, "only the whole-array invariant is owed");
            let failure = &unproved[0];
            assert!(matches!(
                failure.kind,
                terminal_check_tables::obligations::ObligationKind::DataDomain { clause: 0, .. }
            ));
            assert!(
                failure.consumed.is_some(),
                "the write opens an actual invariant window"
            );
            let write_start = negative_source
                .find("(@mutable bytes as -Utf8)[0] = 65u8;")
                .unwrap();
            let write_end = write_start + "(@mutable bytes as -Utf8)[0] = 65u8;".len();
            assert!(
                matches!(
                    failure.site,
                    terminal_check_tables::program::SourceOrigin::Authored(site)
                        if site.span.start >= write_start && site.span.end <= write_end
                ),
                "only the authored byte write may owe this restoration: {failure:?}"
            );
        }
        other => panic!(
            "a UTF-8-destroying write must fail its whole-array invariant, \
             not parsing, type selection, cast formation, or an unserved observer: {other:?}"
        ),
    }
}

#[test]
fn a_qualified_window_proves_its_domain_without_qualifying_the_raw_subslice() {
    let program = r#"use {omega}/language/core/collections/byte_observation.omg;

domain [u8]::Utf8 requires |byte_observation|::valid_utf8(@self[..]);
machine whole<'bytes>(bytes: @'bytes [u8] in Utf8) -> @'bytes [u8] in Utf8
requires bytes.length >= 1
{
    (bytes as -Utf8)[..] as +Utf8
}
machine main() crashes? Trap {
    let bytes: @[u8] in Utf8 = whole("é" as +Utf8);
    transition bytes.length == 2 { true -> {}, false -> bad() }
    machine bad() crashes? Trap { crash Trap; }
}
"#;
    let verdicts = observed_program(program);
    assert!(!verdicts.is_empty());
    for verdict in verdicts {
        let Ok(crate::RouteVerdict::Accepted(accepted)) = verdict else {
            panic!("the complete qualified window must be checked: {verdict:?}");
        };
        for operation in accepted.elaboration.module.operations() {
            if matches!(
                operation.kind,
                terminal_psi::OperationKind::ByteSequenceSubslice { .. }
            ) {
                let result = operation
                    .result
                    .as_structural()
                    .expect("a descriptor result");
                assert!(result.qualifications.is_empty());
                assert!(result.projected_qualifications.is_empty());
                assert!(result.qualification_establishments.is_empty());
            }
        }
        execute_observed(accepted, None);
    }
    let partial = program.replace(
        "(bytes as -Utf8)[..] as +Utf8",
        "(bytes as -Utf8)[1..] as +Utf8",
    );
    let refused = observed_program(&partial);
    assert!(!refused.is_empty());
    for verdict in refused {
        let Ok(crate::RouteVerdict::Rejected { unproved, .. }) = verdict else {
            panic!("a cut inside the UTF-8 encoding must fail its cast: {verdict:?}");
        };
        assert!(
            unproved
                .iter()
                .any(|failure| failure.statement.contains("domain `[u8]::Utf8`")
                    && failure.statement.contains("valid_utf8")
                    && matches!(
                        failure.site,
                        terminal_check_tables::program::SourceOrigin::Authored(_)
                    )),
            "{unproved:?}"
        );
    }
}

#[test]
fn bounded_concat_keeps_its_original_room_a1_execution_oracle() {
    // Use the actual customer body. Only the harness entry spelling changes;
    // both copies, every bound, and the Room A1/length-seven check stay intact.
    let source = include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../../../../../../samples/spec/language/bounded_concat/main.omg"
    ))
    .replace("machine entry_start()", "machine main()");
    let typed = observed_typed(&source);
    let mut verdicts = judge_observed(&typed);
    let accepted = match verdicts.remove(0) {
        Ok(crate::RouteVerdict::Accepted(accepted)) => accepted,
        other => {
            // Keep the failed original program diagnosable without reducing
            // it to a different buffer example or erasing its requirements.
            let owners = crate::source_state::references::collect_program_operand_owners(&typed);
            let unselected: Vec<_> = typed
                .expression_table
                .expression_entries()
                .filter_map(|(handle, node)| {
                    let crate::source_state::expression::ExpressionNode::Call(call) = node else {
                        return None;
                    };
                    if call.target_symbol.is_valid() {
                        return None;
                    }
                    Some((
                        call.target.as_str(),
                        typed.expression_table.source_span(handle),
                        typed.symbols.top_level_candidates_from_source(
                            call.target.as_str(),
                            &[symbols::SymbolKind::Machine],
                            typed.expression_table.source_span(handle),
                        ),
                        owners
                            .expression_owners(handle)
                            .map(|owner| {
                                if typed.symbols.symbols().nodes().is_valid(owner) {
                                    typed.symbols.display_path(owner, "::")
                                } else {
                                    format!("invalid owner {owner:?}")
                                }
                            })
                            .collect::<Vec<_>>(),
                        typed
                            .expression_table
                            .expression_handles(call.arguments)
                            .iter()
                            .map(|argument| {
                                (
                                    typed.expression_table.expression(*argument),
                                    typed
                                        .expression_table
                                        .constructed_value_type_reference(*argument),
                                )
                            })
                            .collect::<Vec<_>>(),
                    ))
                })
                .collect();
            panic!(
                "the kept buffer program must be checked: {other:?}; unselected calls: {unselected:#?}"
            );
        }
    };
    assert!(
        verdicts
            .iter()
            .all(|verdict| matches!(verdict, Ok(crate::RouteVerdict::Accepted(_)))),
        "{verdicts:?}"
    );
    execute_observed(accepted, None);
}

#[test]
fn an_indexed_store_proves_both_prior_and_replacement_byte_contents() {
    let positive = r#"use {omega}/language/core/collections/byte_observation.omg;

domain [u8; 2]::Ascii requires |byte_observation|::ascii_only(@self[..]);
machine put(bytes: @mutable [u8; 2] in Ascii, index: u64, value: u8)
requires index < 2, value <= 127u8
{ (bytes as -Ascii)[index] = value; }
machine main() crashes? Trap {
    mutable bytes: [u8; 2] in Ascii = [65u8, 90u8] as +Ascii;
    put(@mutable bytes, 1, 66u8);
    transition (@bytes as -Ascii)[0] == 65u8 && (@bytes as -Ascii)[1] == 66u8 {
        true -> {}, false -> bad()
    }
    machine bad() crashes? Trap { crash Trap; }
}
"#;
    let mut checked = observed_program(positive);
    let accepted = match checked.remove(0) {
        Ok(crate::RouteVerdict::Accepted(accepted)) => accepted,
        other => panic!("an indexed store must preserve the proved byte bound: {other:?}"),
    };
    execute_observed(accepted, None);
    for negative in [
        positive.replace("index < 2, value <= 127u8", "index < 2"),
        positive.replace(
            "{ (bytes as -Ascii)[index] = value; }",
            "{ (bytes as -Ascii)[0] = 255u8; (bytes as -Ascii)[index] = value; }",
        ),
    ] {
        let verdicts = observed_program(&negative);
        assert!(verdicts.iter().any(|verdict| matches!(verdict,
            Ok(crate::RouteVerdict::Rejected { formations, violations, unproved, unestablished, conflicts, exceeded })
                if formations.is_empty() && violations.is_empty() && unestablished.is_empty()
                    && conflicts.is_empty() && exceeded.is_empty()
                    && unproved.iter().any(|failure| matches!(failure.kind,
                        terminal_check_tables::obligations::ObligationKind::DataDomain { .. }))
        )), "a missing replacement bound or invalid prior cell must not restore the array: {verdicts:?}");
    }
}

#[test]
fn a_saved_assembly_output_keeps_the_guarantees_on_the_value_written() {
    let source = r#"use {omega}/language/core/hardware/assembly.omg;
machine main() -> u64
    reaches |assembly|::MachineControl
{
    mutable value: u64 = 0;
    read_root(@write value);
    value
}

asm machine read_root(value: @write u64)
    reaches |assembly|::MachineControl
    ensures ($value & 4095u64) == 0u64 && $value <= 0xF_FFFF_FFFF_F000u64
{
    read_cr3 $value;
    ret;
}
"#;
    let typed = crate::tests::build_purpose::frontier_with_core(
        source,
        "machine build_entry() {}",
        source_provenance::DependencyScope::Product,
        &[(
            "hardware/assembly.omg",
            "assembly",
            include_str!(
                "../../../../../../../../../../../source/library/core/hardware/assembly.omg"
            ),
        )],
    );
    let verdicts = crate::judge_compilation(crate::tests::calling_policies::prepared(
        typed,
        &["main"],
        terminal_codec::TerminalPublication::Portable,
    ));
    let [Ok(crate::RouteVerdict::Accepted(accepted))] = verdicts.as_slice() else {
        panic!("the CR3 read must establish alignment and range: {verdicts:?}");
    };
    let bytes = terminal_codec::encode_module(&accepted.elaboration.module).unwrap();
    let module = terminal_codec::decode_module(&bytes).unwrap();
    let output = module
        .machines
        .iter()
        .position(|machine| {
            machine
                .structural_parameters
                .iter()
                .any(|formal| formal.access == terminal_psi::StructuralAccess::WriteOnlyBorrow)
        })
        .unwrap();
    let refuses_read = |module: &terminal_psi::TerminalModule| {
        let changed = terminal_codec::encode_module(module).unwrap();
        assert!(matches!(
            terminal_codec::decode_module(&changed),
            Err(terminal_codec::CodecError::MalformedStructuralFoundation(
                "scalar field predicate has no readable declared root"
            ))
        ));
    };

    let mut before = module.clone();
    let contract = &mut before.machines[output].contract;
    contract
        .requires
        .push(contract.ensures[0].proposition.clone());
    refuses_read(&before);

    let mut uncovered = module.clone();
    uncovered.machines[output].contract.published_writes = Some(Vec::new());
    refuses_read(&uncovered);

    // A valid mask on one operand grants no access to the incoming value
    // of that same output in a second comparison.
    use semantic_vocabulary::{ContentPlaceVersion, Proposition, ScalarTerm};
    let mut mixed = module;
    let Proposition::Conjunction(clauses) =
        &mut mixed.machines[output].contract.ensures[0].proposition
    else {
        panic!("expected both the alignment and range guarantees");
    };
    let version = clauses
        .iter_mut()
        .find_map(|clause| match clause {
            Proposition::LessOrEqual(ScalarTerm::IntegerField { version, .. }, _) => Some(version),
            _ => None,
        })
        .unwrap();
    *version = ContentPlaceVersion::Entry;
    refuses_read(&mixed);
}

#[test]
fn checked_inline_assembly_register_and_gdt_operations_publish_and_enforce_authority() {
    const ASSEMBLY_CORE: &str =
        include_str!("../../../../../../../../../../../source/library/core/hardware/assembly.omg");
    let check_source = |source: &str| {
        let typed = crate::tests::build_purpose::frontier_with_core(
            source,
            "machine build_entry() {}",
            source_provenance::DependencyScope::Product,
            &[("hardware/assembly.omg", "assembly", ASSEMBLY_CORE)],
        );
        judge_observed(&typed)
    };

    let positive = r#"use {omega}/language/core/hardware/assembly.omg;

machine main() -> u64
reaches |assembly|::PortIo + |assembly|::MachineControl
{
    mutable status: u8 = 0;
    port_io(@write status);
    mutable cr0: u64 = 0;
    mutable cr3: u64 = 0;
    mutable efer: u64 = 0;
    mutable saved: u64 = 0;
    mutable gdtr: [u8; 10];
    control(@write cr0, @mutable cr3, @write efer, @write saved, @mutable gdtr);
    cr0 ^ cr3 ^ efer ^ saved ^ (status as u64)
    asm machine control(cr0: @write u64, cr3: @mutable u64, efer: @write u64, saved: @write u64, gdtr: @mutable [u8; 10])
    reaches |assembly|::MachineControl {
        cli;
        read_cr0 $cr0;
        read_cr3 $cr3;
        write_cr3 $cr3;
        rdmsr $efer, 3221225600u32;
        pushfq $saved;
        sgdt @write $gdtr;
        lgdt @$gdtr;
        hlt;
        ret;
    }
    asm machine port_io(status: @write u8) reaches |assembly|::PortIo + |assembly|::MachineControl {
        out 1019, 128;
        in $status, 1021;
        ret;
    }
}
"#;
    let verdicts = check_source(positive);
    assert!(!verdicts.is_empty());
    for verdict in verdicts {
        let Ok(crate::RouteVerdict::Accepted(accepted)) = verdict else {
            panic!("cataloged register and GDT assembly operations must pass: {verdict:?}");
        };
        let _publication = accepted
            .publish_invocation()
            .expect("published module with RegisterAccess and GlobalDescriptorTable must validate");
    }

    // Negative twin 1: missing `PortIo` reach on `in` must reject.
    let missing_port = positive.replace(
        "reaches |assembly|::PortIo + |assembly|::MachineControl",
        "reaches |assembly|::MachineControl",
    );
    let verdicts = check_source(&missing_port);
    assert!(
        verdicts
            .iter()
            .any(|v| matches!(v, Ok(crate::RouteVerdict::Rejected { .. }))),
        "port I/O without PortIo reach must reject: {verdicts:?}"
    );

    // Negative twin 2: missing `MachineControl` reach on control/GDT instructions must reject.
    let missing_machine_control = r#"use {omega}/language/core/hardware/assembly.omg;

machine main()
reaches |assembly|::PortIo
{
    mutable gdtr: [u8; 10];
    save_table(@write gdtr);
    asm machine save_table(gdtr: @write [u8; 10]) reaches |assembly|::PortIo { sgdt @write $gdtr; ret; }
}
"#;
    let verdicts = check_source(missing_machine_control);
    assert!(
        verdicts
            .iter()
            .any(|v| matches!(v, Ok(crate::RouteVerdict::Rejected { .. }))),
        "sgdt without MachineControl reach must reject: {verdicts:?}"
    );
}

#[test]
fn checked_inline_assembly_cr3_trap_exits_and_fxstate_contracts() {
    use terminal_check_tables::obligations::{AssemblyInstructionCheck as Check, ObligationKind};

    const ASSEMBLY_CORE: &str =
        include_str!("../../../../../../../../../../../source/library/core/hardware/assembly.omg");
    const ASSEMBLY_MODEL_CORE: &str = include_str!(
        "../../../../../../../../../../../source/library/core/hardware/assembly_model.omg"
    );
    let check_source = |source: &str| {
        let typed = crate::tests::build_purpose::frontier_with_core(
            source,
            "machine build_entry() {}",
            source_provenance::DependencyScope::Product,
            &[
                ("hardware/assembly.omg", "assembly", ASSEMBLY_CORE),
                (
                    "hardware/assembly_model.omg",
                    "assembly_model",
                    ASSEMBLY_MODEL_CORE,
                ),
            ],
        );
        judge_observed(&typed)
    };
    let assert_accepted = |label: &str, source: &str| {
        let verdicts = check_source(source);
        assert!(!verdicts.is_empty(), "{label}: no verdicts");
        for verdict in verdicts {
            let Ok(crate::RouteVerdict::Accepted(accepted)) = verdict else {
                panic!("{label} must pass: {verdict:?}");
            };
            let _publication = accepted
                .publish_invocation()
                .expect("published checked-assembly module must validate");
        }
    };
    let assert_unproved_check = |label: &str, source: &str, expected: Check| {
        let verdicts = check_source(source);
        assert!(
            verdicts.iter().any(|v| matches!(
                v,
                Ok(crate::RouteVerdict::Rejected { unproved, .. }
                    | crate::RouteVerdict::Incomplete(unproved))
                    if unproved.iter().any(|row| matches!(
                        row.kind,
                        ObligationKind::AssemblyInstructionContract { check, .. } if check == expected
                    ))
            )),
            "{label} must reject with unproved {expected:?}: {verdicts:?}"
        );
    };
    let assert_rejected = |label: &str, source: &str| {
        let verdicts = check_source(source);
        assert!(
            verdicts
                .iter()
                .any(|v| matches!(v, Ok(crate::RouteVerdict::Rejected { .. }))),
            "{label} must reject: {verdicts:?}"
        );
    };

    // 1. `mov cr3, reg` / `mov reg, cr3`: positive and negative twins.
    assert_accepted(
        "mov cr3 round-trip and proved page-aligned physical root",
        r#"use {omega}/language/core/hardware/assembly.omg;

machine main(root: u64) -> u64
requires (root & 4095u64) == 0u64 && root <= 4503599627366400u64
reaches |assembly|::MachineControl
{
    mutable cur: u64 = 0;
    update(@mutable cur, root);
    cur
    asm machine update(cur: @mutable u64, root: u64)
    requires (root & 4095u64) == 0u64 && root <= 4503599627366400u64
    reaches |assembly|::MachineControl {
        mov $cur, cr3;
        mov cr3, $cur;
        mov cr3, root;
        ret;
    }
}
"#,
    );
    assert_unproved_check(
        "mov cr3 unaligned root",
        r#"use {omega}/language/core/hardware/assembly.omg;

asm machine main()
reaches |assembly|::MachineControl
{
    mov cr3, 4097u64;
    ret;
}
"#,
        Check::Cr3RootAddress,
    );
    assert_unproved_check(
        "mov cr3 out-of-range physical root",
        r#"use {omega}/language/core/hardware/assembly.omg;

asm machine main()
reaches |assembly|::MachineControl
{
    mov cr3, 18446603336221196288u64;
    ret;
}
"#,
        Check::Cr3RootAddress,
    );
    assert_rejected(
        "mov cr3 without MachineControl reach",
        r#"use {omega}/language/core/hardware/assembly.omg;

asm machine main()
reaches |assembly|::PortIo
{
    mov cr3, 4096u64;
    ret;
}
"#,
    );

    // 1b. `mov reg, cr2`: reads faulting linear address under `MachineControl` without granting memory authority.
    assert_accepted(
        "mov reg, cr2 under MachineControl reach",
        r#"use {omega}/language/core/hardware/assembly.omg;

asm machine main(address: @write u64)
reaches |assembly|::MachineControl
{
    mov $address, cr2;
    ret;
}
"#,
    );
    assert_rejected(
        "mov reg, cr2 without MachineControl reach",
        r#"use {omega}/language/core/hardware/assembly.omg;

asm machine main(address: @write u64)
reaches |assembly|::PortIo
{
    mov $address, cr2;
    ret;
}
"#,
    );

    // 1c. `swapgs`: persistent GS.base regime tracking with positive and negative twins.
    assert_accepted(
        "paired swapgs restores kernel GS.base before normal return",
        r#"use {omega}/language/core/hardware/assembly.omg;

asm machine main()
reaches |assembly|::MachineControl
{
    swapgs;
    swapgs;
    ret;
}
"#,
    );
    assert_accepted(
        "swapgs before non-local sysretq privilege exit",
        r#"use {omega}/language/core/hardware/assembly.omg;

machine main()
reaches |assembly|::MachineControl + |assembly|::InterruptControl
{
    leave();
    asm machine leave() reaches |assembly|::MachineControl + |assembly|::InterruptControl ensures false {
        wrmsr 3221225601u32, 5348058917240832u64;
        wrmsr 3221225602u32, 18446603336221196288u64;
        swapgs;
        sysretq 4194304u64, 514u64;
    }
}
"#,
    );
    assert_rejected(
        "conditional swapgs joining kernel and user GS.base before sysretq must reject",
        r#"use {omega}/language/core/hardware/assembly.omg;

machine main(flag: u32)
reaches |assembly|::MachineControl + |assembly|::InterruptControl
{
    conditional(flag);

    asm machine conditional(flag: u32)
    reaches |assembly|::MachineControl + |assembly|::InterruptControl
    ensures false
    {
        wrmsr 3221225601u32, 5348058917240832u64;
        wrmsr 3221225602u32, 18446603336221196288u64;
        mov ebx, flag;
        test ebx, ebx;
        jz done;
        transition -> swapped;
        asm machine swapped { swapgs; jmp done; }
        asm machine done { sysretq 4194304u64, 514u64; }
    }
}
"#,
    );
    assert_rejected(
        "unpaired swapgs returning to ordinary code must reject",
        r#"use {omega}/language/core/hardware/assembly.omg;

machine main()
reaches |assembly|::MachineControl
{
    exchange();
    asm machine exchange() { swapgs; ret; }
}
"#,
    );
    assert_rejected(
        "calling ordinary Omega machine while user GS.base is active must reject",
        r#"use {omega}/language/core/hardware/assembly.omg;

machine helper() {}

machine main()
reaches |assembly|::MachineControl
{
    exchange();
    helper();
    exchange();
    asm machine exchange() { swapgs; ret; }
}
"#,
    );
    assert_rejected(
        "conditional swapgs joining kernel and user GS.base regimes must reject",
        r#"use {omega}/language/core/hardware/assembly.omg;

machine main(flag: u32)
reaches |assembly|::MachineControl
{
    conditional(flag);

    asm machine conditional(flag: u32)
    reaches |assembly|::MachineControl
    {
        mov ebx, flag;
        test ebx, ebx;
        jz done;
        transition -> swapped;
        asm machine swapped { swapgs; jmp done; }
        asm machine done { ret; }
    }
}
"#,
    );
    assert_rejected(
        "swapgs without MachineControl reach must reject",
        r#"use {omega}/language/core/hardware/assembly.omg;

asm machine main()
reaches |assembly|::PortIo
{
    swapgs;
    swapgs;
    ret;
}
"#,
    );

    // A called helper checks the same exit, with ordinary incoming arguments.
    let lexical_exit = r#"use {omega}/language/core/hardware/assembly.omg;

machine main()
reaches |assembly|::MachineControl + |assembly|::InterruptControl
{
    resume(4096u64, 65536u64);

    asm machine resume(instruction: u64, stack: u64)
    requires instruction == 4096u64 && stack == 65536u64
    reaches |assembly|::MachineControl + |assembly|::InterruptControl
    ensures false
    {
        iretq instruction, 27u64, 514u64, stack, 35u64;
    }
}
"#;
    assert_accepted("lexical iretq helper with ordinary arguments", lexical_exit);
    assert_unproved_check(
        "lexical iretq helper still checks RIP",
        &lexical_exit.replace("4096u64", "140737488355328u64"),
        Check::IretCanonicalRip,
    );

    // 2. `iretq`: Ring-0, Ring-3, `@frame`, linear ack, and negative twins.
    assert_accepted(
        "iretq Ring-0 5-operand exit",
        r#"use {omega}/language/core/hardware/assembly.omg;

machine main()
reaches |assembly|::MachineControl + |assembly|::InterruptControl
{
    leave();
    asm machine leave()
    reaches |assembly|::MachineControl + |assembly|::InterruptControl
    ensures false
    {
        iretq 18446603336221196288u64, 8u64, 514u64, 18446603336221200384u64, 16u64;
    }
}
"#,
    );
    assert_accepted(
        "iretq Ring-3 @frame exit",
        r#"use {omega}/language/core/hardware/assembly.omg;

machine main()
reaches |assembly|::MachineControl + |assembly|::InterruptControl
{
    let frame: [u64; 5] = [4096, 27, 514, 65536, 35];
    leave(@frame);
    asm machine leave(frame: @[u64; 5])
    requires frame[0] == 4096u64 && frame[1] == 27u64 && frame[2] == 514u64 && frame[3] == 65536u64 && frame[4] == 35u64
    reaches |assembly|::MachineControl + |assembly|::InterruptControl
    ensures false
    {
        iretq @frame;
    }
}
"#,
    );
    assert_unproved_check(
        "iretq non-canonical RIP",
        r#"use {omega}/language/core/hardware/assembly.omg;

machine main()
reaches |assembly|::MachineControl + |assembly|::InterruptControl
{
    leave();
    asm machine leave()
    reaches |assembly|::MachineControl + |assembly|::InterruptControl
    ensures false
    {
        iretq 140737488355328u64, 8u64, 514u64, 4096u64, 16u64;
    }
}
"#,
        Check::IretCanonicalRip,
    );
    assert_unproved_check(
        "iretq non-canonical RSP",
        r#"use {omega}/language/core/hardware/assembly.omg;

machine main()
reaches |assembly|::MachineControl + |assembly|::InterruptControl
{
    leave();
    asm machine leave()
    reaches |assembly|::MachineControl + |assembly|::InterruptControl
    ensures false
    {
        iretq 4096u64, 8u64, 514u64, 140737488355328u64, 16u64;
    }
}
"#,
        Check::IretCanonicalRsp,
    );
    assert_unproved_check(
        "iretq invalid Ring-1 selector",
        r#"use {omega}/language/core/hardware/assembly.omg;

machine main()
reaches |assembly|::MachineControl + |assembly|::InterruptControl
{
    leave();
    asm machine leave()
    reaches |assembly|::MachineControl + |assembly|::InterruptControl
    ensures false
    {
        iretq 4096u64, 9u64, 514u64, 8192u64, 17u64;
    }
}
"#,
        Check::IretSelectors,
    );
    assert_unproved_check(
        "iretq LDT selector",
        r#"use {omega}/language/core/hardware/assembly.omg;

machine main()
reaches |assembly|::MachineControl + |assembly|::InterruptControl
{
    leave();
    asm machine leave()
    reaches |assembly|::MachineControl + |assembly|::InterruptControl
    ensures false
    {
        iretq 4096u64, 12u64, 514u64, 8192u64, 20u64;
    }
}
"#,
        Check::IretSelectors,
    );
    assert_unproved_check(
        "iretq Ring-3 selector with kernel RIP",
        r#"use {omega}/language/core/hardware/assembly.omg;

machine main()
reaches |assembly|::MachineControl + |assembly|::InterruptControl
{
    leave();
    asm machine leave()
    reaches |assembly|::MachineControl + |assembly|::InterruptControl
    ensures false
    {
        iretq 18446603336221196288u64, 27u64, 514u64, 8192u64, 35u64;
    }
}
"#,
        Check::IretSelectors,
    );
    assert_unproved_check(
        "iretq unsafe RFLAGS with IOPL",
        r#"use {omega}/language/core/hardware/assembly.omg;

machine main()
reaches |assembly|::MachineControl + |assembly|::InterruptControl
{
    leave();
    asm machine leave()
    reaches |assembly|::MachineControl + |assembly|::InterruptControl
    ensures false
    {
        iretq 4096u64, 8u64, 12802u64, 8192u64, 16u64;
    }
}
"#,
        Check::TrapSafeRflags,
    );
    assert_rejected(
        "iretq missing InterruptControl reach",
        r#"use {omega}/language/core/hardware/assembly.omg;

machine main()
reaches |assembly|::MachineControl
{
    leave();
    asm machine leave()
    reaches |assembly|::MachineControl
    ensures false
    {
        iretq 4096u64, 8u64, 514u64, 8192u64, 16u64;
    }
}
"#,
    );
    assert_accepted(
        "iretq honors consumed linear interrupt acknowledgement",
        r#"use {omega}/language/core/hardware/assembly.omg;

data IrqAck [linear] { vector: u8; }

machine finish_ack(ack: IrqAck) -> u8 {
    let IrqAck { vector } = ack;
    vector
}

machine main(ack: IrqAck)
reaches |assembly|::MachineControl + |assembly|::InterruptControl
{
    let _: u8 = finish_ack(ack);
    leave();
    asm machine leave()
    reaches |assembly|::MachineControl + |assembly|::InterruptControl
    ensures false
    {
        iretq 4096u64, 8u64, 514u64, 8192u64, 16u64;
    }
}
"#,
    );
    let pending_ack = r#"use {omega}/language/core/hardware/assembly.omg;

data IrqAck [linear] { vector: u8; }

machine main(ack: IrqAck)
reaches |assembly|::MachineControl + |assembly|::InterruptControl
{
    leave();
    asm machine leave()
    reaches |assembly|::MachineControl + |assembly|::InterruptControl
    ensures false
    {
        iretq 4096u64, 8u64, 514u64, 8192u64, 16u64;
    }
}
"#;
    assert_rejected(
        "iretq rejects unconsumed linear interrupt acknowledgement",
        pending_ack,
    );
    let wrapped = pending_ack.replace(
        "    leave();",
        "    transfer();
    machine transfer()
    reaches |assembly|::MachineControl + |assembly|::InterruptControl
    ensures false
    {
        leave();
    }",
    );
    assert_rejected("wrapping iretq cannot abandon an acknowledgement", &wrapped);
    assert_accepted(
        "the same wrapped transfer without an outstanding acknowledgement",
        &wrapped.replace("main(ack: IrqAck)", "main()"),
    );

    // 3. `sysret` / `sysretq`: positive and negative twins.
    // STAR: kernel CS = 0x0008 (bits 47..32), sysret base = 0x0013 (bits 63..48) -> 0x0013_0008_0000_0000 = 5348058917240832
    // LSTAR: 0xffff_8000_0000_1000 = 18446603336221196288
    assert_accepted(
        "sysretq with valid STAR/LSTAR, canonical user RCX, and safe R11",
        r#"use {omega}/language/core/hardware/assembly.omg;

machine main()
reaches |assembly|::MachineControl + |assembly|::InterruptControl
{
    leave();
    asm machine leave()
    reaches |assembly|::MachineControl + |assembly|::InterruptControl
    ensures false
    {
        wrmsr 3221225601u32, 5348058917240832u64;
        wrmsr 3221225602u32, 18446603336221196288u64;
        sysretq 4096u64, 514u64;
    }
}
"#,
    );
    assert_unproved_check(
        "sysret kernel upper-half RCX rejected",
        r#"use {omega}/language/core/hardware/assembly.omg;

machine main()
reaches |assembly|::MachineControl + |assembly|::InterruptControl
{
    leave();
    asm machine leave()
    reaches |assembly|::MachineControl + |assembly|::InterruptControl
    ensures false
    {
        wrmsr 3221225601u32, 5348058917240832u64;
        wrmsr 3221225602u32, 18446603336221196288u64;
        sysret 18446603336221196288u64, 514u64;
    }
}
"#,
        Check::SysretCanonicalUserRip,
    );
    assert_unproved_check(
        "sysret unsafe R11 rejected",
        r#"use {omega}/language/core/hardware/assembly.omg;

machine main()
reaches |assembly|::MachineControl + |assembly|::InterruptControl
{
    leave();
    asm machine leave()
    reaches |assembly|::MachineControl + |assembly|::InterruptControl
    ensures false
    {
        wrmsr 3221225601u32, 5348058917240832u64;
        wrmsr 3221225602u32, 18446603336221196288u64;
        sysretq 4096u64, 512u64;
    }
}
"#,
        Check::TrapSafeRflags,
    );
    assert_unproved_check(
        "sysret missing STAR configuration rejected",
        r#"use {omega}/language/core/hardware/assembly.omg;

machine main()
reaches |assembly|::MachineControl + |assembly|::InterruptControl
{
    leave();
    asm machine leave()
    reaches |assembly|::MachineControl + |assembly|::InterruptControl
    ensures false
    {
        wrmsr 3221225602u32, 18446603336221196288u64;
        sysretq 4096u64, 514u64;
    }
}
"#,
        Check::SysretStarConfiguration,
    );
    assert_unproved_check(
        "sysret missing LSTAR configuration rejected",
        r#"use {omega}/language/core/hardware/assembly.omg;

machine main()
reaches |assembly|::MachineControl + |assembly|::InterruptControl
{
    leave();
    asm machine leave()
    reaches |assembly|::MachineControl + |assembly|::InterruptControl
    ensures false
    {
        wrmsr 3221225601u32, 5348058917240832u64;
        sysretq 4096u64, 514u64;
    }
}
"#,
        Check::SysretLstarConfiguration,
    );
    assert_unproved_check(
        "sysret stale STAR overwritten by invalid write rejected",
        r#"use {omega}/language/core/hardware/assembly.omg;

machine main()
reaches |assembly|::MachineControl + |assembly|::InterruptControl
{
    leave();
    asm machine leave()
    reaches |assembly|::MachineControl + |assembly|::InterruptControl
    ensures false
    {
        wrmsr 3221225601u32, 5348058917240832u64;
        wrmsr 3221225602u32, 18446603336221196288u64;
        wrmsr 3221225601u32, 0u64;
        sysretq 4096u64, 514u64;
    }
}
"#,
        Check::SysretStarConfiguration,
    );

    // 3b. `wrmsr` with compiler-sealed symbolic entry-stub identity for `IA32_LSTAR`.
    assert_accepted(
        "wrmsr sealed entry-stub identity to IA32_LSTAR satisfies sysret without numeric code addresses",
        r#"use {omega}/language/core/hardware/assembly.omg;

asm machine syscall_entry()
reaches |assembly|::MachineControl
{
    hlt;
    ret;
}

machine main()
reaches |assembly|::MachineControl + |assembly|::InterruptControl
{
    leave();
    asm machine leave()
    reaches |assembly|::MachineControl + |assembly|::InterruptControl
    ensures false
    {
        wrmsr 3221225601u32, 5348058917240832u64;
        wrmsr 3221225602u32, syscall_entry;
        sysretq 4096u64, 514u64;
    }
}
"#,
    );
    assert_accepted(
        "wrmsr sealed asm machine entry-stub identity with contracted IA32_LSTAR parameter",
        r#"use {omega}/language/core/hardware/assembly.omg;

asm machine syscall_stub()
reaches |assembly|::MachineControl
{
    hlt;
    ret;
}

asm machine main(msr: u32)
requires msr == 3221225602u32
reaches |assembly|::MachineControl
{
    wrmsr msr, syscall_stub;
    ret;
}
"#,
    );
    assert_accepted(
        "wrmsr sealed entry-stub write to IA32_LSTAR overrides earlier invalid numeric write",
        r#"use {omega}/language/core/hardware/assembly.omg;

asm machine syscall_entry()
reaches |assembly|::MachineControl
{
    hlt;
    ret;
}

machine main()
reaches |assembly|::MachineControl + |assembly|::InterruptControl
{
    leave();
    asm machine leave()
    reaches |assembly|::MachineControl + |assembly|::InterruptControl
    ensures false
    {
        wrmsr 3221225601u32, 5348058917240832u64;
        wrmsr 3221225602u32, 0u64;
        wrmsr 3221225602u32, syscall_entry;
        sysretq 4096u64, 514u64;
    }
}
"#,
    );
    assert_unproved_check(
        "wrmsr sealed entry-stub identity to IA32_STAR (non-LSTAR MSR) rejected",
        r#"use {omega}/language/core/hardware/assembly.omg;

asm machine syscall_entry()
reaches |assembly|::MachineControl
{
    hlt;
    ret;
}

asm machine main()
reaches |assembly|::MachineControl
{
    wrmsr 3221225601u32, syscall_entry;
    ret;
}
"#,
        Check::MsrSealedEntryIndex,
    );
    assert_unproved_check(
        "wrmsr sealed entry-stub identity to unconstrained MSR index rejected",
        r#"use {omega}/language/core/hardware/assembly.omg;

asm machine syscall_entry()
reaches |assembly|::MachineControl
{
    hlt;
    ret;
}

asm machine main(msr: u32)
reaches |assembly|::MachineControl
{
    wrmsr msr, syscall_entry;
    ret;
}
"#,
        Check::MsrSealedEntryIndex,
    );
    assert_unproved_check(
        "sysret rejects sealed IA32_LSTAR overwritten by later invalid numeric write",
        r#"use {omega}/language/core/hardware/assembly.omg;

asm machine syscall_entry()
reaches |assembly|::MachineControl
{
    hlt;
    ret;
}

machine main()
reaches |assembly|::MachineControl + |assembly|::InterruptControl
{
    leave();
    asm machine leave()
    reaches |assembly|::MachineControl + |assembly|::InterruptControl
    ensures false
    {
        wrmsr 3221225601u32, 5348058917240832u64;
        wrmsr 3221225602u32, syscall_entry;
        wrmsr 3221225602u32, 0u64;
        sysretq 4096u64, 514u64;
    }
}
"#,
        Check::SysretLstarConfiguration,
    );
    assert_rejected(
        "wrmsr sealed entry-stub identity without MachineControl reach rejected",
        r#"use {omega}/language/core/hardware/assembly.omg;

asm machine syscall_entry()
reaches |assembly|::MachineControl
{
    hlt;
    ret;
}

asm machine main()
reaches none
{
    wrmsr 3221225602u32, syscall_entry;
    ret;
}
"#,
    );
    assert_rejected(
        "wrmsr sealed entry-stub operand naming a data type rejected",
        r#"use {omega}/language/core/hardware/assembly.omg;

data NotAnEntry { word: u64; }

asm machine main()
reaches |assembly|::MachineControl
{
    wrmsr 3221225602u32, NotAnEntry;
    ret;
}
"#,
    );

    // 3b. Full-context non-returning `iretq` and `sysretq` exits restoring GPRs and user RSP.
    assert_accepted(
        "full-context iretq @frame, @regs Ring-3 exit",
        r#"use {omega}/language/core/hardware/assembly.omg;

machine main(frame: @[u64; 5], regs: @[u64; 15])
requires frame[0] <= 140737488355327u64 && frame[1] == 27u64 && frame[2] == 514u64 && frame[3] <= 140737488355327u64 && frame[4] == 35u64
reaches |assembly|::MachineControl + |assembly|::InterruptControl
{
    leave(frame, regs);
    asm machine leave(frame: @[u64; 5], regs: @[u64; 15])
    requires frame[0] <= 140737488355327u64 && frame[1] == 27u64 && frame[2] == 514u64 && frame[3] <= 140737488355327u64 && frame[4] == 35u64
    reaches |assembly|::MachineControl + |assembly|::InterruptControl
    ensures false
    {
        iretq @frame, @regs;
    }
}
"#,
    );
    assert_accepted(
        "full-context iretq 5 scalar operands + @regs Ring-0 exit",
        r#"use {omega}/language/core/hardware/assembly.omg;

machine main(regs: @[u64; 15])
reaches |assembly|::MachineControl + |assembly|::InterruptControl
{
    leave(regs);
    asm machine leave(regs: @[u64; 15])
    reaches |assembly|::MachineControl + |assembly|::InterruptControl
    ensures false
    {
        iretq 4096u64, 8u64, 514u64, 8192u64, 16u64, @regs;
    }
}
"#,
    );
    assert_rejected(
        "full-context iretq wrong register-block length rejected",
        r#"use {omega}/language/core/hardware/assembly.omg;

machine main(frame: @[u64; 5], regs: @[u64; 14])
requires frame[0] <= 140737488355327u64 && frame[1] == 27u64 && frame[2] == 514u64 && frame[3] <= 140737488355327u64 && frame[4] == 35u64
reaches |assembly|::MachineControl + |assembly|::InterruptControl
{
    leave(frame, regs);
    asm machine leave(frame: @[u64; 5], regs: @[u64; 14])
    requires frame[0] <= 140737488355327u64 && frame[1] == 27u64 && frame[2] == 514u64 && frame[3] <= 140737488355327u64 && frame[4] == 35u64
    reaches |assembly|::MachineControl + |assembly|::InterruptControl
    ensures false
    {
        iretq @frame, @regs;
    }
}
"#,
    );
    assert_rejected(
        "full-context iretq write-only register-block borrow rejected",
        r#"use {omega}/language/core/hardware/assembly.omg;

machine main(frame: @[u64; 5], regs: @write [u64; 15])
requires frame[0] <= 140737488355327u64 && frame[1] == 27u64 && frame[2] == 514u64 && frame[3] <= 140737488355327u64 && frame[4] == 35u64
reaches |assembly|::MachineControl + |assembly|::InterruptControl
{
    leave(frame, regs);
    asm machine leave(frame: @[u64; 5], regs: @write [u64; 15])
    requires frame[0] <= 140737488355327u64 && frame[1] == 27u64 && frame[2] == 514u64 && frame[3] <= 140737488355327u64 && frame[4] == 35u64
    reaches |assembly|::MachineControl + |assembly|::InterruptControl
    ensures false
    {
        iretq @frame, @write regs;
    }
}
"#,
    );
    assert_accepted(
        "full-context sysretq with canonical user RIP, user RSP, sealed LSTAR, swapgs, and @regs",
        r#"use {omega}/language/core/hardware/assembly.omg;

asm machine syscall_entry()
reaches |assembly|::MachineControl
{
    hlt;
    ret;
}

machine main(regs: @[u64; 15])
reaches |assembly|::MachineControl + |assembly|::InterruptControl
{
    leave(regs);
    asm machine leave(regs: @[u64; 15])
    reaches |assembly|::MachineControl + |assembly|::InterruptControl
    ensures false
    {
        wrmsr 3221225601u32, 5348058917240832u64;
        wrmsr 3221225602u32, syscall_entry;
        swapgs;
        sysretq 4096u64, 514u64, 16384u64, @regs;
    }
}
"#,
    );
    assert_unproved_check(
        "full-context sysretq kernel-half user_rsp rejected",
        r#"use {omega}/language/core/hardware/assembly.omg;

asm machine syscall_entry()
reaches |assembly|::MachineControl
{
    hlt;
    ret;
}

machine main(regs: @[u64; 15])
reaches |assembly|::MachineControl + |assembly|::InterruptControl
{
    leave(regs);
    asm machine leave(regs: @[u64; 15])
    reaches |assembly|::MachineControl + |assembly|::InterruptControl
    ensures false
    {
        wrmsr 3221225601u32, 5348058917240832u64;
        wrmsr 3221225602u32, syscall_entry;
        sysretq 4096u64, 514u64, 18446603336221196288u64, @regs;
    }
}
"#,
        Check::SysretCanonicalUserRsp,
    );
    assert_rejected(
        "full-context sysretq wrong register-block length rejected",
        r#"use {omega}/language/core/hardware/assembly.omg;

asm machine syscall_entry()
reaches |assembly|::MachineControl
{
    hlt;
    ret;
}

machine main(regs: @[u64; 16])
reaches |assembly|::MachineControl + |assembly|::InterruptControl
{
    leave(regs);
    asm machine leave(regs: @[u64; 16])
    reaches |assembly|::MachineControl + |assembly|::InterruptControl
    ensures false
    {
        wrmsr 3221225601u32, 5348058917240832u64;
        wrmsr 3221225602u32, syscall_entry;
        sysretq 4096u64, 514u64, 16384u64, @regs;
    }
}
"#,
    );
    assert_rejected(
        "full-context sysretq unconsumed linear acknowledgement rejected",
        r#"use {omega}/language/core/hardware/assembly.omg;

data IrqAck [linear] { vector: u8; }

asm machine syscall_entry()
reaches |assembly|::MachineControl
{
    hlt;
    ret;
}

machine main(ack: IrqAck, regs: @[u64; 15])
reaches |assembly|::MachineControl + |assembly|::InterruptControl
{
    leave(regs);
    asm machine leave(regs: @[u64; 15])
    reaches |assembly|::MachineControl + |assembly|::InterruptControl
    ensures false
    {
        wrmsr 3221225601u32, 5348058917240832u64;
        wrmsr 3221225602u32, syscall_entry;
        sysretq 4096u64, 514u64, 16384u64, @regs;
    }
}
"#,
    );

    // 4. `fxsave64` / `fxrstor64`: unprivileged (`reaches none`), 16-byte alignment, and control restoration.
    assert_accepted(
        "fxsave64/fxrstor64 canonical round-trip under reaches none",
        r#"asm machine main(saved: @mutable [u8; 512], user: @[u8; 512])
requires align_of(saved) >= 16u64 && align_of(user) >= 16u64
reaches none
{
    fxsave64 @mutable saved;
    fxrstor64 @user;
    fxrstor64 @saved;
    ret;
}
"#,
    );
    assert_accepted(
        "fxrstor64 arbitrary controls followed by iretq non-local exit",
        r#"use {omega}/language/core/hardware/assembly.omg;

machine main(user: @[u8; 512])
requires align_of(user) >= 16u64
reaches |assembly|::MachineControl + |assembly|::InterruptControl
{
    leave(user);
    asm machine leave(user: @[u8; 512])
    requires align_of(user) >= 16u64
    reaches |assembly|::MachineControl + |assembly|::InterruptControl
    ensures false
    {
        fxrstor64 @user;
        iretq 4096u64, 27u64, 514u64, 65536u64, 35u64;
    }
}
"#,
    );
    assert_unproved_check(
        "fxsave64 unaligned buffer rejected",
        r#"asm machine main(buf: @mutable [u8; 512])
reaches none
{
    fxsave64 @mutable buf;
    ret;
}
"#,
        Check::FxStateBufferAlignment,
    );
    assert_unproved_check(
        "fxsave64 plain local byte array alignment 1 rejected",
        r#"machine main()
reaches none
{
    mutable buf: [u8; 512];
    save(@mutable buf);
    asm machine save(buf: @mutable [u8; 512])
    reaches none
    {
        fxsave64 @mutable buf;
        ret;
    }
}
"#,
        Check::FxStateBufferAlignment,
    );
    assert_rejected(
        "fxrstor64 arbitrary controls resuming ordinary return rejected",
        r#"asm machine main(user: @[u8; 512])
requires align_of(user) >= 16u64
reaches none
{
    fxrstor64 @user;
    ret;
}
"#,
    );
    assert_rejected(
        "fxsave64 mutated before fxrstor64 cannot re-establish canonical controls",
        r#"asm machine main(saved: @mutable [u8; 512], user: @[u8; 512])
requires align_of(saved) >= 16u64 && align_of(user) >= 16u64
reaches none
{
    fxsave64 @mutable saved;
    fxrstor64 @user;
    mov saved[0u64], 0u8;
    fxrstor64 @saved;
    ret;
}
"#,
    );
    // 5. Descriptor/context array borrows must not exceed their source slot access.
    assert_accepted(
        "full-context iretq accepts readable mutable GPR array borrow",
        r#"use {omega}/language/core/hardware/assembly.omg;

machine main(gprs: @mutable [u64; 15])
reaches |assembly|::MachineControl + |assembly|::InterruptControl
{
    let frame: [u64; 5] = [4096, 27, 514, 65536, 35];
    leave(gprs, @frame);
    asm machine leave(gprs: @mutable [u64; 15], frame: @[u64; 5])
    requires frame[0] == 4096u64 && frame[1] == 27u64 && frame[2] == 514u64 && frame[3] == 65536u64 && frame[4] == 35u64
    reaches |assembly|::MachineControl + |assembly|::InterruptControl
    ensures false
    {
        iretq @frame, @gprs;
    }
}
"#,
    );
    assert_rejected(
        "full-context iretq rejects forging a readable @gprs borrow from a @write parameter",
        r#"use {omega}/language/core/hardware/assembly.omg;

machine main(gprs: @write [u64; 15])
reaches |assembly|::MachineControl + |assembly|::InterruptControl
{
    let frame: [u64; 5] = [4096, 27, 514, 65536, 35];
    leave(gprs, @frame);
    asm machine leave(gprs: @write [u64; 15], frame: @[u64; 5])
    requires frame[0] == 4096u64 && frame[1] == 27u64 && frame[2] == 514u64 && frame[3] == 65536u64 && frame[4] == 35u64
    reaches |assembly|::MachineControl + |assembly|::InterruptControl
    ensures false
    {
        iretq @frame, @gprs;
    }
}
"#,
    );
    assert_rejected(
        "fxsave64 rejects forging a @mutable borrow from a shared @[u8; 512] parameter",
        r#"asm machine main(buf: @[u8; 512])
requires align_of(buf) >= 16u64
reaches none
{
    fxsave64 @mutable buf;
    ret;
}
"#,
    );
}

#[test]
fn checked_descriptor_control_operations_publish_and_enforce_authority_and_bounds() {
    const ASSEMBLY_CORE: &str =
        include_str!("../../../../../../../../../../../source/library/core/hardware/assembly.omg");
    const CODE_SEGMENT_CORE: &str = include_str!(
        "../../../../../../../../../../../source/library/core/hardware/code_segment.omg"
    );
    const DATA_SEGMENT_CORE: &str = include_str!(
        "../../../../../../../../../../../source/library/core/hardware/data_segment.omg"
    );
    const TASK_REGISTER_CORE: &str = include_str!(
        "../../../../../../../../../../../source/library/core/hardware/task_register.omg"
    );
    let check_source = |source: &str| {
        let typed = crate::tests::build_purpose::frontier_with_core(
            source,
            "machine build_entry() {}",
            source_provenance::DependencyScope::Product,
            &[
                ("hardware/assembly.omg", "assembly", ASSEMBLY_CORE),
                (
                    "hardware/code_segment.omg",
                    "code_segment",
                    CODE_SEGMENT_CORE,
                ),
                (
                    "hardware/data_segment.omg",
                    "data_segment",
                    DATA_SEGMENT_CORE,
                ),
                (
                    "hardware/task_register.omg",
                    "task_register",
                    TASK_REGISTER_CORE,
                ),
            ],
        );
        let find_trait = |trees: &crate::source_state::TypedTrees, name: &str| {
            trees
                .traits()
                .iter()
                .find(|t| t.name.as_str() == name)
                .map(|t| t.symbol)
        };
        let find_conformance = |trees: &crate::source_state::TypedTrees, name: &str| {
            trees
                .conformances()
                .iter()
                .find(|c| trees.symbols.name(c.symbol) == name)
                .map(|c| c.symbol)
        };
        let mut selected = Vec::new();
        for provider_name in [
            "X86CodeSegmentControl",
            "X86DataSegmentControl",
            "X86TaskRegisterControl",
        ] {
            if let Some(declaration) = find_conformance(&typed, provider_name) {
                selected.push(crate::preparation::SelectedDeclaration::Provider(
                    crate::preparation::SelectedProvider {
                        declaration,
                        application: None,
                    },
                ));
            }
        }
        let prepared = crate::preparation::prepare_typed_trees(typed, &[], &selected)
            .expect("prepare descriptor control fixture");
        let trees = prepared.trees();
        let mut supplies = Vec::new();
        for (trait_name, provider_name) in [
            ("CodeSegmentControl", "X86CodeSegmentControl"),
            ("DataSegmentControl", "X86DataSegmentControl"),
            ("TaskRegisterControl", "X86TaskRegisterControl"),
        ] {
            if let (Some(slot), Some(provider)) = (
                find_trait(trees, trait_name),
                find_conformance(trees, provider_name),
            ) {
                supplies.push(crate::lowering::Supply { slot, provider });
            }
        }
        let main = crate::tests::build_purpose::symbol(trees, "main");
        crate::judge_compilation(
            crate::lowering::prepare_compilation(
                &prepared,
                crate::lowering::Compilation {
                    calling: None,
                    providers: None,
                    declaration_metadata: &[],
                    entries: &[main],
                    subjects: &[],
                    purpose: source_provenance::DependencyScope::Product,
                    selected: &[],
                    bindings: &[],
                    supplies: &supplies,
                },
                terminal_codec::TerminalPublication::Invocation,
            )
            .expect("descriptor control fixture must lower to checker input")
            .program,
        )
    };

    let positive = r#"use {omega}/language/core/hardware/assembly.omg;
use {omega}/language/core/hardware/code_segment.omg;
use {omega}/language/core/hardware/data_segment.omg;
use {omega}/language/core/hardware/task_register.omg;

machine main(tss: @[u8; 104]) -> u16
reaches |assembly|::MachineControl + |code_segment|::CodeSegmentControl + |data_segment|::DataSegmentControl + |task_register|::TaskRegisterControl
invokes |code_segment|::CodeSegmentControl
invokes |data_segment|::DataSegmentControl
invokes |task_register|::TaskRegisterControl
{
    mutable gdt: [u64; 5] = [0, 0, 0, 0, 0];
    let cs_ok: bool = |code_segment|::CodeSegmentControl::reload::<5>(@mutable gdt, 8);
    let ds_ok: bool = |data_segment|::DataSegmentControl::reload::<5>(@mutable gdt, 16);
    let tr_ok: bool = |task_register|::TaskRegisterControl::activate::<5>(@mutable gdt, tss, 24);
    let cs: u16 = |code_segment|::CodeSegmentControl::selector();
    let ds: |data_segment|::DataSelectors = |data_segment|::DataSegmentControl::selectors();
    let tr: u16 = |task_register|::TaskRegisterControl::selector();
    let combined: u16 = cs ^ ds.ds ^ ds.es ^ ds.ss ^ ds.fs ^ ds.gs ^ tr;
    transition (cs_ok && ds_ok && tr_ok) {
        true -> { combined },
        false -> { 0 }
    }
}
"#;
    let verdicts = check_source(positive);
    assert!(!verdicts.is_empty());
    let mut saw_reload_code = false;
    let mut saw_reload_data = false;
    let mut saw_activate_tr = false;
    let mut saw_read_tr = false;
    let mut saw_read_seg = 0usize;
    for (part, verdict) in verdicts.into_iter().enumerate() {
        let Ok(crate::RouteVerdict::Accepted(accepted)) = verdict else {
            panic!("descriptor control part {part} must pass: {verdict:?}");
        };
        if part != 0 {
            continue;
        }
        let publication = accepted
            .publish_invocation()
            .expect("published module with descriptor control operations must validate");
        for machine in &publication.artifact.view().module().machines {
            for operation in machine.operations() {
                match &operation.kind {
                    terminal_psi::OperationKind::ReloadSegmentDescriptors {
                        kind: language_core::descriptor_tables::SegmentReload::Code,
                        entries: 5,
                        ..
                    } => saw_reload_code = true,
                    terminal_psi::OperationKind::ReloadSegmentDescriptors {
                        kind: language_core::descriptor_tables::SegmentReload::Data,
                        entries: 5,
                        ..
                    } => saw_reload_data = true,
                    terminal_psi::OperationKind::ActivateTaskRegister { entries: 5, .. } => {
                        saw_activate_tr = true;
                    }
                    terminal_psi::OperationKind::ReadTaskRegister { .. } => saw_read_tr = true,
                    terminal_psi::OperationKind::ReadSegmentSelector { .. } => saw_read_seg += 1,
                    _ => {}
                }
            }
        }
    }
    assert!(
        saw_reload_code && saw_reload_data && saw_activate_tr && saw_read_tr && saw_read_seg >= 6,
        "expected all descriptor operations in published Terminal Psi (code={saw_reload_code}, data={saw_reload_data}, activate_tr={saw_activate_tr}, read_tr={saw_read_tr}, read_seg={saw_read_seg})"
    );

    // Negative twin 1: omitting `MachineControl` reach must reject.
    let missing_authority = positive.replace("|assembly|::MachineControl + ", "");
    let verdicts = check_source(&missing_authority);
    assert!(
        verdicts
            .iter()
            .any(|v| matches!(v, Ok(crate::RouteVerdict::Rejected { .. }))),
        "descriptor control without MachineControl reach must reject: {verdicts:?}"
    );

    // Negative twin 2: `activate` with Entries = 1 violates Entries >= 2 and must reject.
    let out_of_range = r#"use {omega}/language/core/hardware/assembly.omg;
use {omega}/language/core/hardware/task_register.omg;

machine main(tss: @[u8; 104]) -> bool
reaches |assembly|::MachineControl + |task_register|::TaskRegisterControl
invokes |task_register|::TaskRegisterControl
{
    mutable gdt: [u64; 1] = [0];
    |task_register|::TaskRegisterControl::activate::<1>(@mutable gdt, tss, 8)
}
"#;
    let verdicts = check_source(out_of_range);
    assert!(
        verdicts
            .iter()
            .any(|v| matches!(v, Ok(crate::RouteVerdict::Rejected { .. }))),
        "activate_task_register with Entries=1 must reject: {verdicts:?}"
    );
}

#[test]
fn exact_control_hardware_entry_asm_machines_model_arrival_frames_gs_regime_and_linear_ack() {
    use terminal_psi::{AssemblyExitConstraint, AssemblyHardwareEntry};

    macro_rules! core {
        ($file:literal) => {
            (
                $file,
                "",
                include_str!(concat!(
                    env!("CARGO_MANIFEST_DIR"),
                    "/../../../../../../../source/library/core/",
                    $file
                )),
            )
        };
    }
    let core = [
        core!("memory/access.omg"),
        core!("proof/algebra.omg"),
        core!("hardware/assembly.omg"),
        core!("hardware/assembly_model.omg"),
        core!("memory/content.omg"),
        core!("types/conversion.omg"),
        core!("hardware/device.omg"),
        core!("memory/extent.omg"),
        core!("hardware/interrupt.omg"),
        core!("memory/layout.omg"),
        core!("math/nat.omg"),
        core!("types/never.omg"),
        core!("types/option.omg"),
        core!("types/reflect.omg"),
        core!("memory/representation.omg"),
        core!("memory/run.omg"),
        core!("hardware/static_interrupt.omg"),
    ];

    let run = |source: &str, entry_name: &str| {
        let typed = crate::tests::build_purpose::frontier_with_core(
            source,
            "machine build_entry() {}",
            source_provenance::DependencyScope::Product,
            &core,
        );
        let prepared = crate::preparation::prepare_typed_trees(typed, &[], &[]).unwrap();
        let entry = crate::tests::build_purpose::symbol(prepared.trees(), entry_name);
        let lowered = crate::lowering::prepare_compilation(
            &prepared,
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
            terminal_codec::TerminalPublication::Portable,
        );
        match lowered {
            Err(error) => Err(format!("lowering refused: {error:?}")),
            Ok(lowered) => Ok(crate::judge_compilation(lowered.program)),
        }
    };

    let assert_accepted_entry =
        |label: &str, source: &str, entry_name: &str, expected: AssemblyHardwareEntry| {
            let verdicts =
                run(source, entry_name).unwrap_or_else(|err| panic!("{label} must lower: {err}"));
            assert!(!verdicts.is_empty(), "{label}: no verdicts");
            let mut saw_expected = false;
            for verdict in verdicts {
                let Ok(crate::RouteVerdict::Accepted(accepted)) = verdict else {
                    panic!("{label} must pass: {verdict:?}");
                };
                let publication = accepted
                    .publish()
                    .expect("published exact-control hardware-entry module must validate");
                let bytes = publication.artifact.to_bytes();
                let decoded = terminal_codec::CanonicalTerminalArtifact::from_bytes(&bytes)
                    .expect("exact-control hardware-entry artifact must round-trip wire codec");
                if decoded.semantic_module().machines.iter().any(|m| {
                    m.blocks.iter().any(|b| {
                        b.assembly_exit == Some(AssemblyExitConstraint::HardwareEntryExit(expected))
                    })
                }) {
                    saw_expected = true;
                }
            }
            assert!(
                saw_expected,
                "{label}: expected HardwareEntryExit({expected:?}) in published Terminal Psi"
            );
        };

    let assert_refused = |label: &str, source: &str, entry_name: &str| match run(source, entry_name)
    {
        Err(_) => {}
        Ok(verdicts) => assert!(
            verdicts
                .iter()
                .any(|v| matches!(v, Ok(crate::RouteVerdict::Rejected { .. }) | Err(_))),
            "{label} must reject: {verdicts:?}"
        ),
    };

    // 1. 5-qword IDT arrival `asm machine` discharging linear `InterruptAcknowledgement in Pending` across `iretq`.
    let idt_irq = r#"use {omega}/language/core/hardware/assembly.omg;
use {omega}/language/core/hardware/interrupt.omg;

asm machine irq_entry(
    frame: @[u64; 5],
    acknowledgement: |interrupt|::InterruptAcknowledgement in |interrupt|::InterruptAcknowledgement::Pending
)
requires frame[0] <= 140737488355327u64
    && frame[1] == 27u64
    && frame[2] == 514u64
    && frame[3] <= 140737488355327u64
    && frame[4] == 35u64
reaches |assembly|::MachineControl + |assembly|::InterruptControl + |assembly|::PortIo
{
    out 0x20, 0x20;
    iretq @frame;
}
"#;
    assert_accepted_entry(
        "5-qword IDT IRQ asm machine discharges linear Pending acknowledgement across iretq",
        idt_irq,
        "irq_entry",
        AssemblyHardwareEntry::IdtNoErrorCode,
    );

    // Negative twin 1a: `nop` without EOI write leaves linear `Pending` acknowledgement unconsumed at `iretq`.
    assert_refused(
        "IDT IRQ asm machine without hardware EOI write must reject",
        &idt_irq.replace("out 0x20, 0x20;", "nop;"),
        "irq_entry",
    );

    // Negative twin 1b: missing `in Pending` qualification cannot discharge linear acknowledgement via EOI.
    assert_refused(
        "IDT IRQ asm machine without Pending qualification must reject",
        &idt_irq.replace("in |interrupt|::InterruptAcknowledgement::Pending", ""),
        "irq_entry",
    );

    // Negative twin 1c: conditional path skipping EOI before `iretq` must reject.
    let partial_eoi = r#"use {omega}/language/core/hardware/assembly.omg;
use {omega}/language/core/hardware/interrupt.omg;

asm machine irq_entry(
    frame: @[u64; 5],
    acknowledgement: |interrupt|::InterruptAcknowledgement in |interrupt|::InterruptAcknowledgement::Pending
)
requires frame[0] <= 140737488355327u64
    && frame[1] == 27u64
    && frame[2] == 514u64
    && frame[3] <= 140737488355327u64
    && frame[4] == 35u64
reaches |assembly|::MachineControl + |assembly|::InterruptControl + |assembly|::PortIo
{
    mov eax, 1;
    test eax, eax;
    jz skip;
    transition -> ack;

    asm machine ack {
        out 0x20, 0x20;
        jmp exit;
    }

    asm machine skip {
        nop;
        transition -> exit;
    }

    asm machine exit {
        iretq @frame;
    }
}
"#;
    assert_refused(
        "IDT IRQ asm machine skipping EOI on one branch before iretq must reject",
        partial_eoi,
        "irq_entry",
    );

    // 2. 6-qword IDT fault arrival (`[ERROR_CODE, RIP, CS, RFLAGS, RSP, SS]`) reading CR2 and exiting via `iretq`.
    let idt_fault = r#"use {omega}/language/core/hardware/assembly.omg;

asm machine page_fault_entry(frame: @[u64; 6])
requires frame[1] <= 140737488355327u64
    && frame[2] == 27u64
    && frame[3] == 514u64
    && frame[4] <= 140737488355327u64
    && frame[5] == 35u64
reaches |assembly|::MachineControl + |assembly|::InterruptControl
{
    iretq frame[1], frame[2], frame[3], frame[4], frame[5];
}
"#;
    assert_accepted_entry(
        "6-qword IDT fault asm machine models error-code arrival frame across iretq",
        idt_fault,
        "page_fault_entry",
        AssemblyHardwareEntry::IdtErrorCode,
    );

    // Negative twin 2a: invalid 4-word arrival frame rejects.
    assert_refused(
        "4-qword arrival frame in exact-control asm machine must reject",
        r#"use {omega}/language/core/hardware/assembly.omg;

asm machine bad_entry(frame: @[u64; 4])
reaches |assembly|::MachineControl + |assembly|::InterruptControl
{
    iretq frame[0], frame[1], frame[2], frame[3], frame[3];
}
"#,
        "bad_entry",
    );

    // 3. `SYSCALL` exact-control hardware entry with `(user_rip, user_rflags, user_rsp)`,
    // Ring-3 user `GS.base` initial regime, paired `swapgs`, and sealed `IA32_LSTAR` installation.
    let syscall_stub = r#"use {omega}/language/core/hardware/assembly.omg;
use {omega}/language/core/hardware/assembly_model.omg;

asm machine syscall_entry(user_rip: u64, user_rflags: u64, user_rsp: u64)
requires user_rip <= 140737488355327u64
requires user_rflags == 514u64
requires user_rsp <= 140737488355327u64
requires |assembly_model|::model_specific_written(3221225601u32, 5348058917240832u64)
requires |assembly_model|::model_specific_written(3221225602u32, 18446603336221196288u64)
reaches |assembly|::MachineControl + |assembly|::InterruptControl
{
    swapgs;
    swapgs;
    sysretq user_rip, user_rflags;
}

machine main()
reaches |assembly|::MachineControl
{
    install();
    asm machine install() reaches |assembly|::MachineControl { wrmsr 3221225602u32, syscall_entry; ret; }
}
"#;
    assert_accepted_entry(
        "SYSCALL exact-control asm machine with user GS.base entry and paired swapgs passes",
        syscall_stub,
        "syscall_entry",
        AssemblyHardwareEntry::Syscall,
    );

    // Negative twin 3a: SYSCALL entry executing only one `swapgs` leaves kernel GS.base active at `sysretq`!
    assert_refused(
        "SYSCALL exact-control asm machine forgetting exit swapgs before sysretq must reject",
        &syscall_stub.replace("swapgs;\n    swapgs;", "swapgs;"),
        "syscall_entry",
    );

    // Negative twin 3b: SYSCALL entry with wrong scalar arrival arity (2 instead of 3) rejects.
    assert_refused(
        "SYSCALL exact-control asm machine with wrong scalar parameter count must reject",
        r#"use {omega}/language/core/hardware/assembly.omg;
use {omega}/language/core/hardware/assembly_model.omg;

asm machine bad_syscall(user_rip: u64, user_rflags: u64)
requires user_rip <= 140737488355327u64
requires user_rflags == 514u64
requires |assembly_model|::model_specific_written(3221225601u32, 5348058917240832u64)
requires |assembly_model|::model_specific_written(3221225602u32, 18446603336221196288u64)
reaches |assembly|::MachineControl + |assembly|::InterruptControl
{
    sysretq user_rip, user_rflags;
}
"#,
        "bad_syscall",
    );

    // Negative twin 3c: mixing ordinary `ret` and `iretq` in one exact-control asm machine rejects.
    assert_refused(
        "exact-control asm machine mixing ret and iretq must reject",
        r#"use {omega}/language/core/hardware/assembly.omg;

asm machine mixed_entry(frame: @[u64; 5])
requires frame[0] <= 140737488355327u64
    && frame[1] == 27u64
    && frame[2] == 514u64
    && frame[3] <= 140737488355327u64
    && frame[4] == 35u64
reaches |assembly|::MachineControl + |assembly|::InterruptControl
{
    mov eax, 1;
    test eax, eax;
    jz normal_ret;
    transition -> priv_exit;

    asm machine priv_exit {
        iretq @frame;
    }

    asm machine normal_ret {
        ret;
    }
}
"#,
        "mixed_entry",
    );
}

#[test]
fn runtime_cpu_query_reads_the_admitted_target_observations() {
    use language_core::cpu_features::{CpuFeatureSet, X86FeatureSet, X86TargetFeature};
    use terminal_interpreter::{
        TerminalExecutionResult, TerminalExecutionStatus, TerminalProcessorStateEnvironment,
    };

    let typed = crate::tests::build_purpose::frontier_with_core(
        include_str!("../../../../tests/fixtures/cpu_features/positive/runtime_query/main.omg"),
        "machine build_entry() {}",
        source_provenance::DependencyScope::Product,
        &[(
            "hardware/x86_64.omg",
            "x86",
            include_str!(concat!(
                env!("CARGO_MANIFEST_DIR"),
                "/../../../../../../../source/library/core/hardware/x86_64.omg"
            )),
        )],
    );
    let verdicts = judge_observed(&typed);
    assert!(!verdicts.is_empty());
    for verdict in verdicts {
        let Ok(crate::RouteVerdict::Accepted(accepted)) = verdict else {
            panic!("CPU feature query must pass the checker: {verdict:?}");
        };
        let publication = accepted.publish_invocation().unwrap();
        let code = publication.artifact.view();
        let program = terminal_interpreter::TerminalProgram::borrow(code).unwrap();
        let context = terminal_interpreter::terminal_target_context(code, "linux_x86_64");
        for (features, supported) in [
            (X86FeatureSet::from_feature(X86TargetFeature::Avx2), true),
            (X86FeatureSet::BASELINE_X86_64, false),
        ] {
            let state = TerminalProcessorStateEnvironment::x86_64()
                .with_cpu_features(CpuFeatureSet::X86_64(features))
                .unwrap();
            let supplies = program
                .admit_runtime_supplies(terminal_interpreter::TerminalRuntimeSupplyRequest {
                    target_machines: Some(&context),
                    entry: None,
                    installation: None,
                    host_imports: &[],
                    external_completions: &[],
                    target_layouts: None,
                    native_code_layouts: None,
                    x86_flags: None,
                    memory_ordering: None,
                })
                .unwrap()
                .with_processor_state(state)
                .unwrap();
            let mut instance = program
                .instantiate(terminal_interpreter::TerminalInstantiation {
                    installation: Some(&supplies),
                    ..Default::default()
                })
                .unwrap();
            let result = instance
                .invoke(&mut terminal_work::WorkMeter::with_budget(100_000))
                .unwrap();
            if supported {
                assert_eq!(
                    result,
                    TerminalExecutionStatus::Complete(TerminalExecutionResult::Unit)
                );
            } else {
                assert!(matches!(result, TerminalExecutionStatus::Crashed(crash)
                    if crash.cause == semantic_vocabulary::CrashCause::Trap));
            }
        }
    }
}
