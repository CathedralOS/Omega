// Lowering tests build closed bodies directly, so each one states the exact
// scalar program it lowers; the reader's refusals are tested in `read/read.rs`.

use crate::body::Qualification;
use arena::{IdTable, NumericId};
use semantic_vocabulary::{
    BlockId, CrashCause, IntegerSign, IntegerType, IntegerValue, MachineId, ObligationId,
    Proposition, ScalarTerm, ScalarType, ValueId,
};
use terminal_check_tables::bindings::{Content, PlaceOrigin, Segment};
use terminal_check_tables::edges::{Actual, Destination};
use terminal_check_tables::obligations::{CrashSite, ObligationKind};
use terminal_check_tables::values::ValueOrigin;
use terminal_check_tables::{MachineTables, ProgramPoint};
use terminal_psi::{
    CrashPredicateTerm, CrashRouteBucket, CrashRouteGuard, OperationKind, TerminalMachine,
    Terminator,
};

use crate::body::outcome::Outcome;
use crate::body::{
    ArmGuard, Body, CaseSelector, CrashCeiling, Expression, ExpressionKind, Selector, Signature,
    Statement, Strict, Target, Termination, ValueType,
};
use crate::{SourceOrigin, StorageShape, Unpositioned};

mod provider_source_identities {
    use std::sync::Arc;

    use crate::source_inputs::SourceMap;
    use crate::source_symbols::SymbolTableBuilder;
    use source_admission::SourceOrigin;
    use source_provenance::DependencyScope;
    use symbols::{SymbolKind, SymbolNameRef};

    fn typed_sources(bytes: &str, outside_root: bool) -> crate::source_state::TypedTrees {
        let mut sources = SourceMap::default();
        let root = std::path::PathBuf::from("toolchain/core");
        sources.add_with_metadata(
            if outside_root {
                "another-package/provider.omg".into()
            } else {
                root.join("provider.omg")
            },
            bytes.to_owned(),
            root.clone(),
            None,
            SourceOrigin::Toolchain,
        );
        sources.add_with_metadata(
            root.join("contract.omg"),
            "contract bytes".into(),
            root,
            None,
            SourceOrigin::ToolchainContract,
        );
        // User sources have no toolchain identity and need no toolchain hash.
        sources.add_with_metadata(
            "application/main.omg".into(),
            "application bytes".into(),
            "application".into(),
            None,
            SourceOrigin::User,
        );
        let mut symbols = SymbolTableBuilder::with_sources(Some(Arc::new(sources)));
        symbols.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        crate::source_state::TypedTrees {
            symbols: symbols.finish(),
            ..Default::default()
        }
    }

    #[test]
    fn provider_source_identities_share_storage_but_not_source_revisions() {
        let typed = typed_sources("first revision", false);
        let shared = crate::shared_reading(&typed);
        let product = crate::read::Program::with_captures(
            &typed,
            false,
            DependencyScope::Product,
            shared.clone(),
        );
        let witness = crate::read::Program::with_captures(
            &typed,
            true,
            DependencyScope::Product,
            shared.clone(),
        );
        let build = crate::read::Program::with_captures(
            &typed,
            false,
            DependencyScope::Build,
            shared.clone(),
        );
        let sources = product.exact_toolchain_sources().unwrap();
        assert_eq!(sources.len(), 2);
        assert_eq!(sources[0].0, source_text::SourceId(0));
        assert_eq!(sources[1].0, source_text::SourceId(1));
        assert_eq!(
            sources,
            source_admission::source_identity::toolchain_source_identities(
                typed.symbols.source_files()
            )
            .unwrap(),
        );
        for reading in [&product, &witness, &build] {
            assert!(std::ptr::eq(
                sources,
                reading.exact_toolchain_sources().unwrap()
            ));
        }
        let changed = typed_sources("second revision", false);
        let changed = crate::read::Program::new(&changed, false);
        let other = changed.exact_toolchain_sources().unwrap();
        assert_ne!(sources[0].1, other[0].1);
        assert_eq!(sources[1].1, other[1].1);
    }

    #[test]
    fn provider_source_identities_keep_malformed_custody_refused() {
        let typed = typed_sources("same bytes", true);
        let shared = crate::shared_reading(&typed);
        let first = crate::read::Program::with_captures(
            &typed,
            false,
            DependencyScope::Product,
            shared.clone(),
        );
        let second =
            crate::read::Program::with_captures(&typed, true, DependencyScope::Product, shared);
        let refusal = first.exact_toolchain_sources().unwrap_err();
        assert!(refusal.contains("outside its canonical root"), "{refusal}");
        assert_eq!(
            refusal,
            source_admission::source_identity::toolchain_source_identities(
                typed.symbols.source_files()
            )
            .unwrap_err(),
        );
        assert!(std::ptr::eq(
            refusal,
            second.exact_toolchain_sources().unwrap_err()
        ));
    }
}

fn u32_type() -> ScalarType {
    ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 32).unwrap())
}

fn id<T: NumericId>(raw: u64) -> T {
    T::new(raw).unwrap()
}

fn nowhere() -> SourceOrigin {
    SourceOrigin::Unpositioned(Unpositioned::SpanAbsent)
}

fn expression(kind: ExpressionKind, result: Option<ScalarType>) -> Expression {
    Expression {
        call_context: None,
        kind,
        result: result.map(ValueType::plain),
        source: nowhere(),
    }
}

fn integer(value: u128) -> Expression {
    expression(
        ExpressionKind::Integer(IntegerValue::Unsigned(value)),
        Some(u32_type()),
    )
}

fn slot(slot: usize, scalar_type: ScalarType) -> Expression {
    expression(ExpressionKind::Slot(slot), Some(scalar_type))
}

fn call(callee: u64, arguments: Vec<Expression>, result: Option<ScalarType>) -> Expression {
    expression(
        ExpressionKind::Call {
            callee: id::<MachineId>(callee).into(),
            arguments,
            designated: None,
            required_contract: None,
            static_reach_binding: None,
            static_reach_arguments: Vec::new(),
            forwarded_binders: Vec::new(),
            proof_arguments: Vec::new(),
        },
        result,
    )
}

fn strict(
    operation: Strict,
    left: Expression,
    right: Expression,
    result: ScalarType,
) -> Expression {
    expression(
        ExpressionKind::Strict {
            operation,
            policy: None,
            left: Box::new(left),
            right: Box::new(right),
        },
        Some(result),
    )
}

fn returns(value: Expression) -> Statement {
    Statement::Arm {
        guard: ArmGuard::Always,
        target: Target::Value(value),
        source: nowhere(),
    }
}

fn signature(parameters: Vec<ScalarType>, result: Option<ScalarType>) -> Signature {
    Signature {
        operational: Default::default(),
        parameters: scalars(parameters),
        erased: Vec::new(),
        borrowed: Vec::new(),
        result: result.map(ValueType::plain),
        membership_requires: Vec::new(),
        membership_ensures: Vec::new(),
        termination_premises: Vec::new(),
        content_ensures: Vec::new(),
        requires: Vec::new(),
        ensures: Vec::new(),
        reaches: crate::Ceiling::Inferred,
        invokes: crate::Ceiling::Inferred,
        crashes: CrashCeiling::Authored(Vec::new()),
        termination: Termination::Silent,
        ranking: None,
    }
}

#[test]
fn emitted_calls_have_behavior_before_any_judgment() {
    let mut bodies = IdTable::default();
    bodies.push(Body {
        assembly_target_requirement: Default::default(),
        slots: Vec::new(),
        statements: vec![
            Statement::discard(call(2, Vec::new(), None)),
            Statement::Arm {
                guard: ArmGuard::Always,
                target: Target::Unit,
                source: nowhere(),
            },
        ],
    });
    bodies.push(Body {
        assembly_target_requirement: Default::default(),
        slots: Vec::new(),
        statements: vec![Statement::Arm {
            guard: ArmGuard::Always,
            target: Target::Unit,
            source: nowhere(),
        }],
    });
    let mut signatures = IdTable::default();
    signatures.push(signature(Vec::new(), None));
    signatures.push(signature(Vec::new(), None));
    let elaboration =
        crate::lower_bodies(id(1), &bodies, &signatures, &IdTable::default()).unwrap();
    let behavior = &elaboration.module.execution.unoptimized_behavior;
    assert_eq!(behavior.len(), 2);
    assert_eq!(behavior[0].machine, id(1));
    assert!(matches!(behavior[0].operations.as_slice(),
        [terminal_psi::UnoptimizedBehaviorOperation::Invocation { callee, .. }] if *callee == id(2)));
    assert!(behavior[1].operations.is_empty());
}

/// Scalar slot or formal types as the body holds them.
fn scalars(types: Vec<ScalarType>) -> Vec<ValueType> {
    types.into_iter().map(ValueType::plain).collect()
}

/// A machine that may return and publishes no crash route.
fn returns_normally() -> Outcome {
    Outcome {
        operational: [false; 2],
        completes_normally: true,
        service_reach: Vec::new(),
        synchronous_entries: Vec::new(),
        crash_routes: Vec::new(),
    }
}

/// Lowers machine 1 against `signatures` (machine 1 first), every machine
/// returning normally with no crash route.
fn lower(body: Body, signatures: Vec<Signature>) -> (TerminalMachine, MachineTables) {
    let outcomes = signatures.iter().map(|_| returns_normally()).collect();
    lower_with(body, signatures, outcomes)
}

/// Lowers machine 1 against `signatures` and `outcomes` (machine 1 first).
fn lower_with(
    body: Body,
    signatures: Vec<Signature>,
    outcomes: Vec<Outcome>,
) -> (TerminalMachine, MachineTables) {
    let lowered = try_lower(body, signatures, outcomes).unwrap();
    assert_module_and_tables_agree(&lowered.machine, &lowered.tables);
    (lowered.machine, lowered.tables)
}

fn try_lower(
    body: Body,
    signatures: Vec<Signature>,
    outcomes: Vec<Outcome>,
) -> terminal_check_tables::Checked<crate::lower::Lowered> {
    let mut signature_table: IdTable<MachineId, Signature> = IdTable::default();
    for signature in signatures {
        signature_table.push(signature);
    }
    let mut outcome_table: IdTable<MachineId, Outcome> = IdTable::default();
    for outcome in outcomes {
        outcome_table.push(outcome);
    }
    lower_records(body, &signature_table, &outcome_table, &IdTable::default())
}

/// Lowers machine 1 with the record types its body and signatures name.
fn lower_records(
    body: Body,
    signatures: &IdTable<MachineId, Signature>,
    outcomes: &IdTable<MachineId, Outcome>,
    records: &IdTable<semantic_vocabulary::StructuralTypeId, crate::body::RecordType>,
) -> terminal_check_tables::Checked<crate::lower::Lowered> {
    let mut bodies: IdTable<MachineId, Body> = IdTable::default();
    bodies.push(body);
    let boundary_signatures = crate::declare::boundaries::BoundaryNamespace::default();
    let signatures = crate::body::Signatures {
        theorems: &[],
        declarations: &IdTable::default(),
        declaration_aliases: None,
        binder_crash_relaxations: None,
        machines: signatures,
        boundaries: &boundary_signatures,
    };
    let declared = crate::lower::places::declare(
        id(1),
        records,
        &bodies,
        signatures.machines.values(),
        &[],
        None,
        terminal_psi::TerminalIdentityTableBuilder::default(),
    )?;
    crate::lower::machine(
        id(1),
        semantic_vocabulary::ContractId::new(1).unwrap(),
        &bodies,
        &[],
        false,
        signatures,
        outcomes,
        &declared.records,
        &declared.structural_types,
        &crate::callables::CallableNamespace::default(),
        &crate::declare::boundaries::BoundaryNamespace::default(),
        false,
        &mut crate::qualifications::Qualifications::default(),
    )
}

/// Every value, edge and obligation the machine names has a table row.
fn assert_module_and_tables_agree(machine: &TerminalMachine, tables: &MachineTables) {
    for block in &machine.blocks {
        for parameter in &block.parameters {
            assert!(tables.values.get(parameter.id).is_some());
        }
        for operation in &block.operations {
            if let Some(result) = operation.result.scalar() {
                let row = tables.values.get(result.id).unwrap();
                assert_eq!(row.origin, ValueOrigin::Operation(operation.id));
                assert_eq!(row.scalar_type, result.scalar_type);
            }
        }
    }
    let edges = machine
        .blocks
        .iter()
        .flat_map(|block| match &block.terminator {
            Terminator::Conditional {
                when_true,
                when_false,
                ..
            } => vec![when_true.edge, when_false.edge],
            Terminator::Jump { edge, .. }
            | Terminator::Return { edge, .. }
            | Terminator::ReturnStructural { edge, .. }
            | Terminator::ReturnUnit { edge, .. }
            | Terminator::Crash { edge, .. }
            | Terminator::InvokeNoNormal { edge, .. } => vec![*edge],
            Terminator::StructuralCase { cases, .. } => {
                cases.iter().map(|case| case.edge).collect()
            }
            other => panic!("unexpected terminator {other:?}"),
        })
        .collect::<Vec<_>>();
    assert_eq!(edges.len(), tables.edges.len());
    for edge in edges {
        assert!(tables.edges.get(edge).is_some());
    }
    // Every structural place the machine declares is a root row, and the
    // root table holds nothing else.
    assert_eq!(machine.structural_places.len(), tables.roots.len());
    for place in &machine.structural_places {
        let root = *tables.roots.get(place.id).unwrap();
        assert_eq!(
            tables.places.get(root).unwrap().origin,
            PlaceOrigin::Root(place.id)
        );
    }
}

fn block(machine: &TerminalMachine, raw: u64) -> &terminal_psi::Block {
    machine
        .blocks
        .iter()
        .find(|block| block.id == id::<BlockId>(raw))
        .unwrap()
}

fn obligations(tables: &MachineTables) -> Vec<ObligationKind> {
    (1..=tables.obligations.len() as u64)
        .map(|raw| tables.obligations.get(id(raw)).unwrap().kind)
        .collect()
}

#[test]
fn strict_operands_and_call_arguments_evaluate_left_to_right() {
    // machine 1() -> u32 { f(2) + g() }  with f = 2, g = 3
    let body = Body {
        assembly_target_requirement: Default::default(),
        slots: Vec::new(),
        statements: vec![returns(strict(
            Strict::Add,
            call(2, vec![integer(2)], Some(u32_type())),
            call(3, Vec::new(), Some(u32_type())),
            u32_type(),
        ))],
    };
    let (machine, tables) = lower(
        body,
        vec![
            signature(Vec::new(), Some(u32_type())),
            signature(vec![u32_type()], Some(u32_type())),
            signature(Vec::new(), Some(u32_type())),
        ],
    );
    let operations = &block(&machine, 1).operations;
    assert_eq!(operations.len(), 4);
    let OperationKind::IntegerConstant { .. } = operations[0].kind else {
        panic!("the argument comes first")
    };
    let literal = operations[0].result.scalar().unwrap().id;
    let OperationKind::Call {
        callee, arguments, ..
    } = &operations[1].kind
    else {
        panic!("then the left call")
    };
    assert_eq!(
        (*callee, arguments.as_slice()),
        (id(2), [literal].as_slice())
    );
    let OperationKind::Call { callee, .. } = &operations[2].kind else {
        panic!("then the right call")
    };
    assert_eq!(*callee, id(3));
    let OperationKind::ExactIntegerAdd {
        left,
        right,
        obligation,
    } = operations[3].kind
    else {
        panic!("then the addition")
    };
    assert_eq!(left, operations[1].result.scalar().unwrap().id);
    assert_eq!(right, operations[2].result.scalar().unwrap().id);
    // The addition is partial: one safety obligation, created before it.
    let row = tables.obligations.get(obligation).unwrap();
    assert_eq!(
        row.kind,
        ObligationKind::OperationSafety {
            site: terminal_check_tables::obligations::ExecutionSite::Operation(operations[3].id)
        }
    );
    assert_eq!(
        row.created_at,
        ProgramPoint::AfterOperation(operations[2].id)
    );
}

#[test]
fn greater_swaps_operands_without_reordering_evaluation() {
    // machine 1(a: u32, b: u32) -> bool { a > b }
    let body = Body {
        assembly_target_requirement: Default::default(),
        slots: scalars(vec![u32_type(), u32_type()]),
        statements: vec![returns(strict(
            Strict::Greater,
            slot(0, u32_type()),
            slot(1, u32_type()),
            ScalarType::Boolean,
        ))],
    };
    let (machine, _) = lower(
        body,
        vec![signature(
            vec![u32_type(), u32_type()],
            Some(ScalarType::Boolean),
        )],
    );
    let OperationKind::IntegerLessThan { left, right } = block(&machine, 1).operations[0].kind
    else {
        panic!("a > b is b < a")
    };
    assert_eq!((left, right), (id::<ValueId>(2), id::<ValueId>(1)));
}

#[test]
fn equality_with_true_is_the_boolean_itself() {
    // machine 1(a: u32, b: u32) -> bool { (a < b) == true }, which is how a
    // transition's `true ->` arm tests its subject.
    let body = Body {
        assembly_target_requirement: Default::default(),
        slots: scalars(vec![u32_type(), u32_type()]),
        statements: vec![returns(strict(
            Strict::Equal,
            strict(
                Strict::Less,
                slot(0, u32_type()),
                slot(1, u32_type()),
                ScalarType::Boolean,
            ),
            expression(ExpressionKind::Boolean(true), Some(ScalarType::Boolean)),
            ScalarType::Boolean,
        ))],
    };
    let (machine, _) = lower(
        body,
        vec![signature(
            vec![u32_type(), u32_type()],
            Some(ScalarType::Boolean),
        )],
    );
    let operations = &block(&machine, 1).operations;
    assert!(matches!(
        operations.as_slice(),
        [operation] if matches!(operation.kind, OperationKind::IntegerLessThan { .. })
    ));
}

#[test]
fn equality_with_false_still_compares() {
    // `(a < b) == false` is not rewritten: only `== true` is the subject.
    let body = Body {
        assembly_target_requirement: Default::default(),
        slots: scalars(vec![u32_type(), u32_type()]),
        statements: vec![returns(strict(
            Strict::Equal,
            strict(
                Strict::Less,
                slot(0, u32_type()),
                slot(1, u32_type()),
                ScalarType::Boolean,
            ),
            expression(ExpressionKind::Boolean(false), Some(ScalarType::Boolean)),
            ScalarType::Boolean,
        ))],
    };
    let (machine, _) = lower(
        body,
        vec![signature(
            vec![u32_type(), u32_type()],
            Some(ScalarType::Boolean),
        )],
    );
    assert!(
        block(&machine, 1)
            .operations
            .iter()
            .any(|operation| matches!(operation.kind, OperationKind::BooleanEqual { .. }))
    );
}

fn short_circuit(conjunction: bool) -> (TerminalMachine, MachineTables) {
    // machine 1() -> bool { f() && g() } (or `||`)
    let body = Body {
        assembly_target_requirement: Default::default(),
        slots: Vec::new(),
        statements: vec![returns(expression(
            ExpressionKind::ShortCircuit {
                conjunction,
                left: Box::new(call(2, Vec::new(), Some(ScalarType::Boolean))),
                right: Box::new(call(3, Vec::new(), Some(ScalarType::Boolean))),
            },
            Some(ScalarType::Boolean),
        ))],
    };
    lower(
        body,
        vec![
            signature(Vec::new(), Some(ScalarType::Boolean)),
            signature(Vec::new(), Some(ScalarType::Boolean)),
            signature(Vec::new(), Some(ScalarType::Boolean)),
        ],
    )
}

#[test]
fn conjunction_evaluates_the_right_operand_only_on_the_true_edge() {
    let (machine, tables) = short_circuit(true);
    let entry = block(&machine, 1);
    let left = entry.operations[0].result.scalar().unwrap().id;
    let Terminator::Conditional {
        condition,
        when_true,
        when_false,
    } = &entry.terminator
    else {
        panic!("the left operand decides")
    };
    assert_eq!(*condition, left);
    // True: evaluate the right operand, which is the only call in block 2.
    assert_eq!((when_true.target, when_true.arguments.len()), (id(2), 0));
    let right_block = block(&machine, 2);
    let [right_call] = right_block.operations.as_slice() else {
        panic!("block 2 holds only the right call")
    };
    // False: the join, carrying the false left value as the result.
    assert_eq!(
        (when_false.target, when_false.arguments.as_slice()),
        (id(3), [left].as_slice())
    );
    let Terminator::Jump {
        target, arguments, ..
    } = &right_block.terminator
    else {
        panic!("the right block jumps to the join")
    };
    assert_eq!(
        (*target, arguments.as_slice()),
        (id(3), [right_call.result.scalar().unwrap().id].as_slice())
    );
    let join = block(&machine, 3);
    let [result] = join.parameters.as_slice() else {
        panic!("the join's one parameter is the result")
    };
    let Terminator::Return { value, .. } = join.terminator else {
        panic!("the machine returns the joined value")
    };
    assert_eq!(value, result.id);
    assert_eq!(
        tables.values.get(result.id).unwrap().origin,
        ValueOrigin::BlockParameter {
            block: id(3),
            position: 0
        }
    );
}

#[test]
fn disjunction_evaluates_the_right_operand_only_on_the_false_edge() {
    let (machine, _) = short_circuit(false);
    let Terminator::Conditional {
        when_true,
        when_false,
        ..
    } = &block(&machine, 1).terminator
    else {
        panic!("the left operand decides")
    };
    assert_eq!((when_true.target, when_true.arguments.len()), (id(3), 1));
    assert_eq!((when_false.target, when_false.arguments.len()), (id(2), 0));
}

#[test]
fn associating_one_connective_preserves_mixed_call_order() {
    let boolean_call = |callee| call(callee, Vec::new(), Some(ScalarType::Boolean));
    let combine = |conjunction, left, right| {
        expression(
            ExpressionKind::ShortCircuit {
                conjunction,
                left: Box::new(left),
                right: Box::new(right),
            },
            Some(ScalarType::Boolean),
        )
    };
    for left_associated in [true, false] {
        let both = combine(true, boolean_call(2), boolean_call(3));
        let either = if left_associated {
            combine(
                false,
                combine(false, both, boolean_call(4)),
                boolean_call(5),
            )
        } else {
            combine(
                false,
                both,
                combine(false, boolean_call(4), boolean_call(5)),
            )
        };
        let (machine, _) = lower(
            Body {
                assembly_target_requirement: Default::default(),
                slots: Vec::new(),
                statements: vec![returns(either)],
            },
            vec![signature(Vec::new(), Some(ScalarType::Boolean)); 5],
        );
        // Calls that the first result can skip stay in their own branches.
        // The final two disjunctions share one result, regardless of grouping.
        let between = |source, when_true, when_false| {
            let Terminator::Conditional {
                when_true: yes,
                when_false: no,
                ..
            } = &block(&machine, source).terminator
            else {
                panic!("a mixed guard operand must branch")
            };
            assert_eq!((yes.target, no.target), (id(when_true), id(when_false)));
        };
        for (source, callee) in [(1, 2), (2, 3), (4, 4), (6, 5)] {
            let [operation] = block(&machine, source).operations.as_slice() else {
                panic!("each reached block invokes one operand")
            };
            assert!(matches!(
                operation.kind,
                OperationKind::Call { callee: target, .. } if target == id(callee)
            ));
        }
        between(1, 2, 3);
        between(3, 5, 4);
        between(4, 5, 6);
        assert!(matches!(
            block(&machine, 6).terminator,
            Terminator::Jump { target, .. } if target == id(5)
        ));
        assert!(matches!(
            block(&machine, 5).terminator,
            Terminator::Return { .. }
        ));
    }
}

#[test]
fn every_call_owes_one_requirement_per_callee_requires_clause() {
    // machine 1(x: u32) { f(x); f(x); }  with f requiring two clauses
    let body = Body {
        assembly_target_requirement: Default::default(),
        slots: scalars(vec![u32_type()]),
        statements: vec![
            Statement::discard(call(2, vec![slot(0, u32_type())], None)),
            Statement::discard(call(2, vec![slot(0, u32_type())], None)),
        ],
    };
    let callee = Signature {
        requires: vec![Proposition::Truth, Proposition::Falsehood],
        ..signature(vec![u32_type()], None)
    };
    let (machine, tables) = lower(body, vec![signature(vec![u32_type()], None), callee]);
    assert_eq!(tables.invocations.len(), 2);
    let mut seen = Vec::new();
    for (position, operation) in block(&machine, 1).operations.iter().enumerate() {
        let OperationKind::CallUnit {
            requirement_obligations,
            ..
        } = &operation.kind
        else {
            panic!("both statements are Unit calls")
        };
        let invocation = id(position as u64 + 1);
        let row = tables.invocations.get(invocation).unwrap();
        assert_eq!(&row.requirements, requirement_obligations);
        for (clause, obligation) in requirement_obligations.iter().enumerate() {
            assert_eq!(
                tables.obligations.get(*obligation).unwrap().kind,
                ObligationKind::CallRequirement {
                    invocation,
                    clause: clause as u32
                }
            );
            seen.push(*obligation);
        }
    }
    assert_eq!(seen.len(), 4);
    assert_eq!(obligations(&tables).len(), 4);
}

#[test]
fn every_normal_exit_owes_one_guarantee_per_ensures_clause() {
    // machine 1(a: bool) -> u32 ensures P ensures Q
    //     { transition { a -> 1  _ -> 2 } }
    let body = Body {
        assembly_target_requirement: Default::default(),
        slots: scalars(vec![ScalarType::Boolean]),
        statements: vec![
            Statement::Arm {
                guard: ArmGuard::When(slot(0, ScalarType::Boolean)),
                target: Target::Value(integer(1)),
                source: nowhere(),
            },
            returns(integer(2)),
        ],
    };
    let machine_signature = Signature {
        ensures: vec![Proposition::Truth, Proposition::Falsehood],
        ..signature(vec![ScalarType::Boolean], Some(u32_type()))
    };
    let (machine, tables) = lower(body, vec![machine_signature]);
    let exits = (1..=tables.edges.len() as u64)
        .map(id)
        .filter(|edge| tables.edges.get(*edge).unwrap().destination == Destination::Return)
        .collect::<Vec<_>>();
    assert_eq!(exits.len(), 2);
    // One published identity per clause first, then one guarantee per (exit,
    // clause) naming it.
    let guarantees = obligations(&tables);
    let mut expected = vec![
        ObligationKind::PublishedGuarantee { clause: 0 },
        ObligationKind::PublishedGuarantee { clause: 1 },
    ];
    expected.extend(exits.iter().flat_map(|exit| {
        [0, 1].map(|clause| ObligationKind::NormalGuarantee {
            exit: *exit,
            clause,
            published: id(u64::from(clause) + 1),
        })
    }));
    assert_eq!(guarantees, expected);
    // The module's clauses carry the published identities, not an exit's.
    let clauses = machine
        .contract
        .ensures
        .iter()
        .map(|clause| clause.obligation)
        .collect::<Vec<_>>();
    assert_eq!(clauses, vec![id::<ObligationId>(1), id(2)]);
    // The guarded arm branches; the false edge continues to the last arm.
    let Terminator::Conditional {
        when_true,
        when_false,
        ..
    } = &block(&machine, 1).terminator
    else {
        panic!("the guard branches")
    };
    assert_eq!((when_true.target, when_false.target), (id(2), id(3)));
}

#[test]
fn a_unit_machine_completes_after_its_last_statement() {
    let body = Body {
        assembly_target_requirement: Default::default(),
        slots: scalars(vec![u32_type()]),
        statements: vec![Statement::Bind {
            slot: 0,
            value: integer(4),
        }],
    };
    let lowered = try_lower(
        body,
        vec![signature(vec![u32_type()], None)],
        vec![returns_normally()],
    )
    .unwrap();
    assert!(matches!(
        block(&lowered.machine, 1).terminator,
        Terminator::ReturnUnit { .. }
    ));
    assert!(lowered.tables.places.is_empty() && lowered.writes.is_empty());
}

#[test]
fn every_exact_operation_is_partial_by_the_policy_catalog() {
    use numerics::arithmetic::ArithmeticDomain;
    use numerics::integer_policy::{IntegerPolicyPrimitive as P, integer_policy_bridge};
    // Lowering mints an `OperationSafety` obligation for exactly these.
    for primitive in [
        P::Add,
        P::Subtract,
        P::Multiply,
        P::Divide,
        P::Remainder,
        P::ShiftLeft,
        P::ShiftRight,
    ] {
        assert!(
            !integer_policy_bridge(primitive, ArithmeticDomain::Exact)
                .formation_conditions
                .is_empty()
        );
    }
}

fn sized(sign: IntegerSign, bits: u16) -> ScalarType {
    ScalarType::Integer(IntegerType::new(sign, bits).unwrap())
}

/// `return a as target`, over one formal of type `from`.
fn cast_of_formal(from: ScalarType, target: ScalarType) -> (TerminalMachine, MachineTables) {
    let body = Body {
        assembly_target_requirement: Default::default(),
        slots: scalars(vec![from]),
        statements: vec![returns(expression(
            ExpressionKind::Cast(Box::new(slot(0, from))),
            Some(target),
        ))],
    };
    lower(body, vec![signature(vec![from], Some(target))])
}

#[test]
fn a_cast_is_one_exact_conversion_and_only_a_partial_one_owes_safety() {
    // domains.md, "Carrier casts": "exact widening, or narrowing with
    // representability proved."
    let conversion = |machine: &TerminalMachine| {
        let [operation] = &block(machine, 1).operations[..] else {
            panic!("one operation");
        };
        operation.kind.clone()
    };
    let formal: ValueId = id(1);
    // u8 to u32, and u8 to i16, lose nothing: no obligation.
    for target in [u32_type(), sized(IntegerSign::Signed, 16)] {
        let (machine, tables) = cast_of_formal(sized(IntegerSign::Unsigned, 8), target);
        assert_eq!(
            conversion(&machine),
            OperationKind::IntegerWiden { operand: formal }
        );
        assert_eq!(obligations(&tables), []);
        assert_module_and_tables_agree(&machine, &tables);
    }
    // Narrowing, a change of sign at one width, and signed to a wider
    // unsigned each exclude some operand values.
    for (from, target) in [
        (u32_type(), sized(IntegerSign::Unsigned, 8)),
        (u32_type(), sized(IntegerSign::Signed, 32)),
        (sized(IntegerSign::Signed, 8), u32_type()),
    ] {
        let (machine, tables) = cast_of_formal(from, target);
        let OperationKind::IntegerExactCast {
            operand,
            obligation,
        } = conversion(&machine)
        else {
            panic!("an exact cast");
        };
        assert_eq!(operand, formal);
        let operation = block(&machine, 1).operations[0].id;
        assert_eq!(
            obligations(&tables),
            [ObligationKind::OperationSafety {
                site: terminal_check_tables::obligations::ExecutionSite::Operation(operation)
            }]
        );
        assert_eq!(obligation, id(1));
        assert_module_and_tables_agree(&machine, &tables);
    }
}

#[test]
fn a_value_machine_that_falls_off_its_end_is_refused() {
    let body = Body {
        assembly_target_requirement: Default::default(),
        slots: Vec::new(),
        statements: Vec::new(),
    };
    let refusal = try_lower(
        body,
        vec![signature(Vec::new(), Some(u32_type()))],
        vec![returns_normally()],
    )
    .unwrap_err();
    assert_eq!(
        refusal.reason,
        terminal_check_tables::RefusalReason::Violation
    );
    assert_eq!(refusal.detail, "value machine can fall off its end");
}

fn boolean_slot(slot: usize) -> Expression {
    expression(ExpressionKind::Slot(slot), Some(ScalarType::Boolean))
}

fn crash_arm(guard: Option<Expression>, cause: CrashCause) -> Statement {
    Statement::Arm {
        guard: guard.map_or(ArmGuard::Always, ArmGuard::When),
        target: Target::Crash(cause),
        source: nowhere(),
    }
}

fn decision(value: ValueId, taken: bool) -> CrashPredicateTerm {
    CrashPredicateTerm::new(Proposition::Equal(
        ScalarTerm::Value {
            id: value,
            scalar_type: ScalarType::Boolean,
        },
        ScalarTerm::Boolean(taken),
    ))
}

fn crash_sites(machine: &TerminalMachine) -> Vec<(BlockId, CrashCause, Vec<CrashPredicateTerm>)> {
    machine
        .blocks
        .iter()
        .filter_map(|block| match &block.terminator {
            Terminator::Crash {
                cause, site_guard, ..
            } => Some((block.id, *cause, site_guard.clone())),
            _ => None,
        })
        .collect()
}

/// `crash Trap;` behind a guard is a `Crash` terminator with its cause, and
/// its site guard is the exact incoming conjunction: the earlier arm's guard
/// was false and this arm's guard was true.
#[test]
fn a_crash_is_a_terminator_with_its_cause_and_incoming_conjunction() {
    // machine 1(a: bool, b: bool) { transition { a -> {}  b -> crash Trap  _ -> crash Abort } }
    let body = Body {
        assembly_target_requirement: Default::default(),
        slots: scalars(vec![ScalarType::Boolean, ScalarType::Boolean]),
        statements: vec![
            Statement::Arm {
                guard: ArmGuard::When(boolean_slot(0)),
                target: Target::Unit,
                source: nowhere(),
            },
            crash_arm(Some(boolean_slot(1)), CrashCause::Trap),
            crash_arm(None, CrashCause::Abort),
        ],
    };
    let (machine, _) = lower(
        body,
        vec![signature(
            vec![ScalarType::Boolean, ScalarType::Boolean],
            None,
        )],
    );
    let (a, b) = (id::<ValueId>(1), id::<ValueId>(2));
    // Block 1 branches on a (2 arm, 3 rest); block 3 on b (4 arm, 5 rest).
    assert_eq!(
        crash_sites(&machine),
        vec![
            (
                id(4),
                CrashCause::Trap,
                vec![decision(a, false), decision(b, true)]
            ),
            (
                id(5),
                CrashCause::Abort,
                vec![decision(a, false), decision(b, false)]
            ),
        ]
    );
    for (_, _, guard) in crash_sites(&machine) {
        // Canonical: each `Equal` names the value before the literal.
        for term in &guard {
            let Proposition::Equal(ScalarTerm::Value { .. }, ScalarTerm::Boolean(_)) =
                term.proposition()
            else {
                panic!("a decision is the branch value equal to a Boolean")
            };
        }
    }
}

/// Each crash edge has no successor and no conserved obligation to give a
/// fate, and each crash site owes one `CrashCoverage` per cause, created
/// before its terminator.
#[test]
fn every_crash_site_owes_one_coverage_per_cause_on_a_no_successor_edge() {
    let body = Body {
        assembly_target_requirement: Default::default(),
        slots: scalars(vec![ScalarType::Boolean]),
        statements: vec![
            crash_arm(Some(boolean_slot(0)), CrashCause::Trap),
            crash_arm(None, CrashCause::Abort),
        ],
    };
    let (machine, tables) = lower(body, vec![signature(vec![ScalarType::Boolean], None)]);
    let mut coverage = Vec::new();
    for (site, cause, _) in crash_sites(&machine) {
        let Terminator::Crash { edge, .. } = block(&machine, site.get()).terminator else {
            unreachable!()
        };
        let row = tables.edges.get(edge).unwrap();
        assert_eq!(
            (row.source, row.destination, row.dispositions.len()),
            (site, Destination::NoNormal, 0)
        );
        coverage.push(ObligationKind::CrashCoverage {
            site: CrashSite::Block(site),
            cause,
        });
    }
    assert_eq!(obligations(&tables), coverage);
    for raw in 1..=tables.obligations.len() as u64 {
        let row = tables.obligations.get(id(raw)).unwrap();
        let ObligationKind::CrashCoverage {
            site: CrashSite::Block(site),
            ..
        } = row.kind
        else {
            panic!("a crash terminator's site is its block")
        };
        assert_eq!(row.created_at, ProgramPoint::BlockEntry(site));
    }
}

fn routes(causes: &[CrashCause]) -> Vec<CrashRouteBucket> {
    causes
        .iter()
        .map(|cause| CrashRouteBucket {
            cause: *cause,
            alternatives: vec![CrashRouteGuard::Truth],
        })
        .collect()
}

/// A terminal call of a machine with no normal completion is the block's
/// `InvokeNoNormal` terminator. Its crash continuations are the callee's
/// routes with formals replaced by the actuals, and the site owes one
/// `CrashCoverage` per cause besides the callee's `requires` clause.
#[test]
fn a_call_with_no_normal_completion_is_a_no_successor_crash_site() {
    // machine 1(x: u32) { transition { _ -> f(x) } }
    // with f(y: u32) requires P crashes Trap when y < 3 crashes Abort
    let body = Body {
        assembly_target_requirement: Default::default(),
        slots: scalars(vec![u32_type()]),
        statements: vec![returns(call(2, vec![slot(0, u32_type())], None))],
    };
    let formal = ScalarTerm::Value {
        id: id(1),
        scalar_type: u32_type(),
    };
    let three = ScalarTerm::Integer {
        scalar_type: IntegerType::new(IntegerSign::Unsigned, 32).unwrap(),
        value: IntegerValue::Unsigned(3),
    };
    let guarded = CrashRouteGuard::Predicate(CrashPredicateTerm::new(Proposition::LessThan(
        formal,
        three.clone(),
    )));
    let callee_routes = vec![
        CrashRouteBucket {
            cause: CrashCause::Trap,
            alternatives: vec![guarded],
        },
        CrashRouteBucket {
            cause: CrashCause::Abort,
            alternatives: vec![CrashRouteGuard::Truth],
        },
    ];
    let callee = Signature {
        requires: vec![Proposition::Truth],
        crashes: CrashCeiling::Authored(callee_routes.clone()),
        ..no_return_signature(signature(vec![u32_type()], None))
    };
    let (machine, tables) = lower_with(
        body,
        vec![signature(vec![u32_type()], None), callee],
        vec![
            returns_normally(),
            Outcome {
                operational: [false; 2],
                completes_normally: false,
                service_reach: Vec::new(),
                synchronous_entries: Vec::new(),
                crash_routes: callee_routes,
            },
        ],
    );
    let entry = block(&machine, 1);
    let Terminator::InvokeNoNormal {
        edge,
        callee,
        arguments,
        requirement_obligations,
        crash_continuations,
        ..
    } = &entry.terminator
    else {
        panic!("the call is the terminator")
    };
    assert_eq!((*callee, arguments.as_slice()), (id(2), [id(1)].as_slice()));
    // The caller's x is value 1 too, so the substituted guard reads the same
    // here; the actual it names is the caller's value.
    assert_eq!(
        crash_continuations,
        &vec![
            CrashRouteBucket {
                cause: CrashCause::Trap,
                alternatives: vec![CrashRouteGuard::Predicate(CrashPredicateTerm::new(
                    Proposition::LessThan(
                        ScalarTerm::Value {
                            id: arguments[0],
                            scalar_type: u32_type()
                        },
                        three
                    )
                ))],
            },
            CrashRouteBucket {
                cause: CrashCause::Abort,
                alternatives: vec![CrashRouteGuard::Truth],
            },
        ]
    );
    let row = tables.edges.get(*edge).unwrap();
    assert_eq!(row.destination, Destination::NoNormal);
    let invocation = tables.invocations.get(id(1)).unwrap();
    assert_eq!(
        invocation.site,
        semantic_vocabulary::InvocationSite::InvokeNoNormal(*edge)
    );
    assert_eq!(&invocation.requirements, requirement_obligations);
    assert_eq!(
        obligations(&tables),
        vec![
            ObligationKind::CallRequirement {
                invocation: id(1),
                clause: 0
            },
            ObligationKind::CrashCoverage {
                site: CrashSite::Block(id(1)),
                cause: CrashCause::Trap
            },
            ObligationKind::CrashCoverage {
                site: CrashSite::Block(id(1)),
                cause: CrashCause::Abort
            },
        ]
    );
    // No normal exit, so no return edge and no guarantee.
    assert_eq!(tables.edges.len(), 1);
}

#[test]
fn a_private_crash_outcome_does_not_replace_the_published_call_contract() {
    // The helper's signature explicitly promises no crash. A separate body
    // outcome cannot donate a wider public contract to this invocation.
    let body = Body {
        assembly_target_requirement: Default::default(),
        slots: Vec::new(),
        statements: vec![returns(call(2, Vec::new(), None))],
    };
    let (machine, tables) = lower_with(
        body,
        vec![signature(Vec::new(), None), signature(Vec::new(), None)],
        vec![
            returns_normally(),
            Outcome {
                crash_routes: routes(&[CrashCause::Trap]),
                ..returns_normally()
            },
        ],
    );
    let OperationKind::CallUnit {
        crash_continuations,
        ..
    } = &block(&machine, 1).operations[0].kind
    else {
        panic!("the returning call stays an operation");
    };
    assert!(crash_continuations.is_empty());
    assert!(
        !obligations(&tables)
            .iter()
            .any(|kind| matches!(kind, ObligationKind::CrashCoverage { .. }))
    );
}

#[test]
fn a_declared_crash_ceiling_is_kept_when_the_private_body_has_no_route() {
    let published = routes(&[CrashCause::Trap]);
    let declared = Signature {
        crashes: CrashCeiling::Authored(published.clone()),
        ..signature(Vec::new(), None)
    };
    let (machine, tables) = lower_with(
        Body {
            assembly_target_requirement: Default::default(),
            slots: Vec::new(),
            statements: vec![returns(call(2, Vec::new(), None))],
        },
        vec![declared.clone(), declared],
        vec![
            Outcome {
                crash_routes: published.clone(),
                ..returns_normally()
            },
            returns_normally(),
        ],
    );
    let operation = &block(&machine, 1).operations[0];
    let OperationKind::CallUnit {
        crash_continuations,
        ..
    } = &operation.kind
    else {
        panic!("the returning call stays an operation");
    };
    assert_eq!(crash_continuations, &published);
    assert!(obligations(&tables).iter().any(|kind| matches!(kind,
        ObligationKind::CrashCoverage { site: CrashSite::Operation(site), cause: CrashCause::Trap }
            if *site == operation.id
    )));
}

#[test]
fn an_open_crash_ceiling_retains_the_inferred_body_route() {
    let inferred = routes(&[CrashCause::Trap]);
    let (machine, tables) = lower_with(
        Body {
            assembly_target_requirement: Default::default(),
            slots: Vec::new(),
            statements: vec![returns(call(2, Vec::new(), None))],
        },
        vec![
            Signature {
                crashes: CrashCeiling::Authored(inferred.clone()),
                ..signature(Vec::new(), None)
            },
            Signature {
                crashes: CrashCeiling::Inferred,
                ..signature(Vec::new(), None)
            },
        ],
        vec![
            Outcome {
                crash_routes: inferred.clone(),
                ..returns_normally()
            },
            Outcome {
                crash_routes: inferred.clone(),
                ..returns_normally()
            },
        ],
    );
    let operation = &block(&machine, 1).operations[0];
    let OperationKind::CallUnit {
        crash_continuations,
        ..
    } = &operation.kind
    else {
        panic!("the returning call stays an operation");
    };
    assert_eq!(crash_continuations, &inferred);
    assert!(obligations(&tables).iter().any(|kind| matches!(kind,
        ObligationKind::CrashCoverage { site: CrashSite::Operation(site), cause: CrashCause::Trap }
            if *site == operation.id
    )));
}

/// A call of a machine that may return and may crash stays an operation in
/// the middle of its block. It carries the callee's routes with formals
/// replaced by the actuals, and that operation, not the block, is the crash
/// site: one `CrashCoverage` per cause, created before the call.
#[test]
fn a_call_that_may_return_or_crash_owes_coverage_at_its_operation() {
    // machine 1(x: u32) -> u32 { f(x) + 1 }
    // with f(y: u32) -> u32 crashes Trap when y < 3 crashes Abort
    let body = Body {
        assembly_target_requirement: Default::default(),
        slots: scalars(vec![u32_type()]),
        statements: vec![returns(strict(
            Strict::Add,
            call(2, vec![slot(0, u32_type())], Some(u32_type())),
            integer(1),
            u32_type(),
        ))],
    };
    let three = ScalarTerm::Integer {
        scalar_type: IntegerType::new(IntegerSign::Unsigned, 32).unwrap(),
        value: IntegerValue::Unsigned(3),
    };
    let guarded = |value: ValueId| {
        CrashRouteGuard::Predicate(CrashPredicateTerm::new(Proposition::LessThan(
            ScalarTerm::Value {
                id: value,
                scalar_type: u32_type(),
            },
            three.clone(),
        )))
    };
    let callee_routes = vec![
        CrashRouteBucket {
            cause: CrashCause::Trap,
            alternatives: vec![guarded(id(1))],
        },
        CrashRouteBucket {
            cause: CrashCause::Abort,
            alternatives: vec![CrashRouteGuard::Truth],
        },
    ];
    let callee = Signature {
        crashes: CrashCeiling::Authored(callee_routes.clone()),
        ..signature(vec![u32_type()], Some(u32_type()))
    };
    let (machine, tables) = lower_with(
        body,
        vec![signature(vec![u32_type()], Some(u32_type())), callee],
        vec![
            Outcome {
                operational: [false; 2],
                completes_normally: true,
                service_reach: Vec::new(),
                synchronous_entries: Vec::new(),
                crash_routes: routes(&[CrashCause::Trap, CrashCause::Abort]),
            },
            Outcome {
                operational: [false; 2],
                completes_normally: true,
                service_reach: Vec::new(),
                synchronous_entries: Vec::new(),
                crash_routes: callee_routes,
            },
        ],
    );
    // One block: the call does not end it.
    assert_eq!(machine.blocks.len(), 1);
    let entry = block(&machine, 1);
    let call_operation = &entry.operations[0];
    let OperationKind::Call {
        callee,
        arguments,
        crash_continuations,
        ..
    } = &call_operation.kind
    else {
        panic!("the call is the block's first operation")
    };
    assert_eq!((*callee, arguments.as_slice()), (id(2), [id(1)].as_slice()));
    assert_eq!(
        crash_continuations,
        &vec![
            CrashRouteBucket {
                cause: CrashCause::Trap,
                alternatives: vec![guarded(arguments[0])],
            },
            CrashRouteBucket {
                cause: CrashCause::Abort,
                alternatives: vec![CrashRouteGuard::Truth],
            },
        ]
    );
    assert!(matches!(entry.terminator, Terminator::Return { .. }));
    let site = CrashSite::Operation(call_operation.id);
    let coverage: Vec<_> = obligations(&tables)
        .into_iter()
        .filter(|kind| matches!(kind, ObligationKind::CrashCoverage { .. }))
        .collect();
    assert_eq!(
        coverage,
        vec![
            ObligationKind::CrashCoverage {
                site,
                cause: CrashCause::Trap
            },
            ObligationKind::CrashCoverage {
                site,
                cause: CrashCause::Abort
            },
        ]
    );
    for raw in 1..=tables.obligations.len() as u64 {
        let row = tables.obligations.get(id(raw)).unwrap();
        if matches!(row.kind, ObligationKind::CrashCoverage { .. }) {
            // The call is the first operation, so the point before it is
            // the block entry.
            assert_eq!(row.created_at, ProgramPoint::BlockEntry(id(1)));
        }
    }
}

/// state_contracts.md, "Statements after a call that never returns": "When
/// checked call information excludes normal return, the call has no normal
/// successor", wherever the call is written. In `f() + 1` the call is the
/// block's terminator and the addition after it on that path is not
/// lowered: it owes no range, and no return is made, so nothing owes the
/// result either.
#[test]
fn a_call_that_never_returns_inside_an_expression_ends_its_path() {
    // machine 1() -> u32 { f() + 1 }
    let body = Body {
        assembly_target_requirement: Default::default(),
        slots: Vec::new(),
        statements: vec![returns(strict(
            Strict::Add,
            call(2, Vec::new(), Some(u32_type())),
            integer(1),
            u32_type(),
        ))],
    };
    let lowered = try_lower(
        body,
        vec![
            signature(Vec::new(), Some(u32_type())),
            no_return_signature(signature(Vec::new(), Some(u32_type()))),
        ],
        vec![returns_normally(), never_returns()],
    )
    .unwrap();
    assert_module_and_tables_agree(&lowered.machine, &lowered.tables);
    assert_eq!(lowered.machine.blocks.len(), 1);
    assert!(matches!(
        block(&lowered.machine, 1).terminator,
        Terminator::InvokeNoNormal { callee, .. } if callee == id(2)
    ));
    assert_eq!(obligations(&lowered.tables), Vec::new());
    assert!(lowered.sources.unreachable.is_empty());
}

/// A binding whose initializer never completes ends the body as a call
/// written as its own statement does: one row, at the first statement after
/// the binding, naming the call ("an enclosing statement that itself can
/// never complete is not separately warned").
#[test]
fn a_binding_of_a_call_that_never_returns_ends_the_body() {
    // machine 1() { let x = f(); let y = x + 1; }
    let mut never = call(2, Vec::new(), Some(u32_type()));
    never.source = authored(10);
    let mut sum = strict(Strict::Add, slot(0, u32_type()), integer(1), u32_type());
    sum.source = authored(20);
    let body = Body {
        assembly_target_requirement: Default::default(),
        slots: scalars(vec![u32_type(), u32_type()]),
        statements: vec![
            Statement::Bind {
                slot: 0,
                value: never,
            },
            Statement::Bind {
                slot: 1,
                value: sum,
            },
        ],
    };
    let lowered = try_lower(
        body,
        vec![
            signature(Vec::new(), None),
            no_return_signature(signature(Vec::new(), Some(u32_type()))),
        ],
        vec![returns_normally(), never_returns()],
    )
    .unwrap();
    assert_module_and_tables_agree(&lowered.machine, &lowered.tables);
    assert_eq!(lowered.machine.blocks.len(), 1);
    assert_eq!(obligations(&lowered.tables), Vec::new());
    assert_eq!(
        lowered.sources.unreachable,
        vec![crate::Unreachable {
            statement: authored(20).into(),
            call: authored(10).into(),
        }]
    );
}

/// The right operand of `||` runs only on the left operand's false edge, so
/// a call there that never returns ends that branch and not the join: the
/// join is entered by the left operand's edge alone and the machine returns
/// from it. Nothing is unreachable.
#[test]
fn a_right_operand_that_never_returns_ends_only_its_branch() {
    // machine 1(a: bool) -> bool { a || f() }
    let body = Body {
        assembly_target_requirement: Default::default(),
        slots: scalars(vec![ScalarType::Boolean]),
        statements: vec![returns(expression(
            ExpressionKind::ShortCircuit {
                conjunction: false,
                left: Box::new(boolean_slot(0)),
                right: Box::new(call(2, Vec::new(), Some(ScalarType::Boolean))),
            },
            Some(ScalarType::Boolean),
        ))],
    };
    let lowered = try_lower(
        body,
        vec![
            signature(vec![ScalarType::Boolean], Some(ScalarType::Boolean)),
            no_return_signature(signature(Vec::new(), Some(ScalarType::Boolean))),
        ],
        vec![returns_normally(), never_returns()],
    )
    .unwrap();
    assert_module_and_tables_agree(&lowered.machine, &lowered.tables);
    let machine = &lowered.machine;
    assert_eq!(machine.blocks.len(), 3);
    let Terminator::Conditional { when_true, .. } = &block(machine, 1).terminator else {
        panic!(
            "the left operand decides: {:?}",
            block(machine, 1).terminator
        );
    };
    assert!(matches!(
        block(machine, 2).terminator,
        Terminator::InvokeNoNormal { callee, .. } if callee == id(2)
    ));
    assert!(matches!(
        block(machine, 3).terminator,
        Terminator::Return { .. }
    ));
    let arrivals: Vec<_> = machine
        .blocks
        .iter()
        .flat_map(|block| match &block.terminator {
            Terminator::Conditional {
                when_true,
                when_false,
                ..
            } => vec![when_true.target, when_false.target],
            Terminator::Jump { target, .. } => vec![*target],
            _ => Vec::new(),
        })
        .filter(|target| *target == when_true.target)
        .collect();
    assert_eq!(
        arrivals.len(),
        1,
        "the join has the left operand's arrival only"
    );
    assert!(lowered.sources.unreachable.is_empty());
}

#[test]
fn a_never_returning_argument_stops_later_arguments_and_the_outer_call() {
    let mut first = call(3, Vec::new(), Some(u32_type()));
    first.source = authored(10);
    let mut later = call(4, Vec::new(), Some(u32_type()));
    later.source = authored(20);
    let body = Body {
        assembly_target_requirement: Default::default(),
        slots: scalars(vec![u32_type()]),
        statements: vec![
            Statement::Bind {
                slot: 0,
                value: call(2, vec![first, later.clone()], Some(u32_type())),
            },
            Statement::discard(later),
        ],
    };
    let lowered = try_lower(
        body,
        vec![
            signature(Vec::new(), Some(u32_type())),
            signature(vec![u32_type(), u32_type()], Some(u32_type())),
            no_return_signature(signature(Vec::new(), Some(u32_type()))),
            signature(Vec::new(), Some(u32_type())),
        ],
        vec![
            returns_normally(),
            returns_normally(),
            never_returns(),
            returns_normally(),
        ],
    )
    .unwrap();
    assert_module_and_tables_agree(&lowered.machine, &lowered.tables);
    assert_eq!(lowered.machine.blocks.len(), 1);
    assert!(block(&lowered.machine, 1).operations.is_empty());
    assert!(matches!(block(&lowered.machine, 1).terminator,
        Terminator::InvokeNoNormal { callee, .. } if callee == id(3)));
    assert_eq!(
        lowered.sources.unreachable,
        vec![crate::Unreachable {
            statement: authored(20).into(),
            call: authored(10).into(),
        }]
    );
}

#[test]
fn a_never_returning_record_base_stops_its_field_projection() {
    let body = Body {
        assembly_target_requirement: Default::default(),
        slots: Vec::new(),
        statements: vec![returns(member(
            of_type(
                ExpressionKind::Call {
                    callee: id::<semantic_vocabulary::MachineId>(2).into(),
                    required_contract: None,
                    static_reach_binding: None,
                    static_reach_arguments: Vec::new(),
                    forwarded_binders: Vec::new(),
                    proof_arguments: Vec::new(),
                    arguments: Vec::new(),
                    designated: None,
                },
                point(),
            ),
            0,
            u32_type().into(),
        ))],
    };
    let mut signatures = IdTable::default();
    signatures.push(signature(Vec::new(), Some(u32_type())));
    signatures.push(no_return_signature(shaped(Vec::new(), Some(point()))));
    let mut outcomes = IdTable::default();
    outcomes.push(returns_normally());
    outcomes.push(never_returns());
    let lowered = lower_records(body, &signatures, &outcomes, &records()).unwrap();
    assert_module_and_tables_agree(&lowered.machine, &lowered.tables);
    assert!(block(&lowered.machine, 1).operations.is_empty());
    assert!(matches!(block(&lowered.machine, 1).terminator,
        Terminator::InvokeNoNormal { callee, .. } if callee == id(2)));
}

#[test]
fn a_refused_operand_is_not_a_never_returning_evaluation() {
    let body = Body {
        assembly_target_requirement: Default::default(),
        slots: Vec::new(),
        statements: vec![returns(strict(
            Strict::Add,
            slot(99, u32_type()),
            call(2, Vec::new(), Some(u32_type())),
            u32_type(),
        ))],
    };
    let refusal = try_lower(
        body,
        vec![
            signature(Vec::new(), Some(u32_type())),
            no_return_signature(signature(Vec::new(), Some(u32_type()))),
        ],
        vec![returns_normally(), never_returns()],
    )
    .unwrap_err();
    assert_eq!(
        refusal.reason,
        terminal_check_tables::RefusalReason::ForeignIdentity
    );
    assert!(refusal.detail.contains("slot is past the end"));
}

#[test]
fn a_never_returning_later_pattern_keeps_earlier_match_arrivals() {
    let body = Body {
        assembly_target_requirement: Default::default(),
        slots: scalars(vec![u32_type()]),
        statements: vec![returns(expression(
            ExpressionKind::Match {
                subjects: vec![crate::body::MatchOperand {
                    capture: arena::Handle::from_arena_index(1),
                    value: slot(0, u32_type()),
                }],
                arms: vec![
                    (Selector::Value(integer(1)), integer(7)),
                    (
                        Selector::Value(call(2, Vec::new(), Some(u32_type()))),
                        integer(9),
                    ),
                ],
                default: Some(Box::new(integer(11))),
            },
            Some(u32_type()),
        ))],
    };
    let lowered = try_lower(
        body,
        vec![
            signature(vec![u32_type()], Some(u32_type())),
            no_return_signature(signature(Vec::new(), Some(u32_type()))),
        ],
        vec![returns_normally(), never_returns()],
    )
    .unwrap();
    assert_module_and_tables_agree(&lowered.machine, &lowered.tables);
    assert_eq!(
        lowered
            .machine
            .blocks
            .iter()
            .filter(|block| matches!(block.terminator, Terminator::Return { .. }))
            .count(),
        1
    );
    assert_eq!(
        lowered
            .machine
            .blocks
            .iter()
            .filter(|block| matches!(block.terminator, Terminator::InvokeNoNormal { .. }))
            .count(),
        1
    );
    let constants: Vec<_> = lowered
        .machine
        .operations()
        .filter_map(|operation| match operation.kind {
            OperationKind::IntegerConstant {
                value: IntegerValue::Unsigned(value),
            } => Some(value),
            _ => None,
        })
        .collect();
    assert_eq!(constants, [1, 7]);
}

/// An authored position, so a test can tell two constructs apart.
fn authored(start: usize) -> SourceOrigin {
    SourceOrigin::Authored(source_text::SourceSpan::new(
        source_text::SourceId(0),
        source_text::Span::new(start, start + 1),
    ))
}

fn no_return_signature(signature: Signature) -> Signature {
    Signature {
        ensures: vec![Proposition::Falsehood],
        ..signature
    }
}

fn never_returns() -> Outcome {
    Outcome {
        operational: [false; 2],
        completes_normally: false,
        ..returns_normally()
    }
}

/// state_contracts.md, "Statements after a call that never returns": "the
/// call has no normal successor", and what follows contributes "no executed
/// continuation, no synthetic Unit result, no cleanup edge after the call".
/// The call is the block's terminator and nothing after it is lowered: the
/// addition that would owe its range owes nothing, the machine has one
/// block and one edge, and the first statement left out is recorded with
/// the call, once, however many follow.
#[test]
fn statements_after_a_call_that_never_returns_are_not_lowered() {
    // machine 1(x: u32) { f(); let erased = 0; let y = x + 1; g(); }
    let mut call_f = call(2, Vec::new(), None);
    call_f.source = authored(10);
    let mut sum = strict(Strict::Add, slot(0, u32_type()), integer(1), u32_type());
    sum.source = authored(20);
    let mut call_g = call(3, Vec::new(), None);
    call_g.source = authored(30);
    let body = Body {
        assembly_target_requirement: Default::default(),
        slots: scalars(vec![u32_type(), u32_type(), u32_type()]),
        statements: vec![
            Statement::discard(call_f),
            Statement::Witness {
                slot: 1,
                term: integer(0),
            },
            Statement::Bind {
                slot: 2,
                value: sum,
            },
            Statement::discard(call_g),
        ],
    };
    let lowered = try_lower(
        body,
        vec![
            signature(vec![u32_type()], None),
            no_return_signature(signature(Vec::new(), None)),
            signature(Vec::new(), None),
        ],
        vec![returns_normally(), never_returns(), returns_normally()],
    )
    .unwrap();
    assert_module_and_tables_agree(&lowered.machine, &lowered.tables);
    assert_eq!(lowered.machine.blocks.len(), 1);
    let entry = block(&lowered.machine, 1);
    assert!(entry.operations.is_empty());
    assert!(matches!(
        entry.terminator,
        Terminator::InvokeNoNormal { callee, .. } if callee == id(2)
    ));
    assert_eq!(obligations(&lowered.tables), Vec::new());
    assert_eq!(
        lowered.sources.unreachable,
        vec![crate::Unreachable {
            statement: authored(20).into(),
            call: authored(10).into(),
        }]
    );
}

/// "The call can return on some paths: the continuation is checked on those
/// returning paths." The same body against a callee that may return is
/// lowered whole: the addition owes its range and nothing is recorded as
/// unreachable.
#[test]
fn statements_after_a_call_that_may_return_are_lowered() {
    // machine 1(x: u32) { f(); let y = x + 1; }
    let body = Body {
        assembly_target_requirement: Default::default(),
        slots: scalars(vec![u32_type(), u32_type()]),
        statements: vec![
            Statement::discard(call(2, Vec::new(), None)),
            Statement::Bind {
                slot: 1,
                value: strict(Strict::Add, slot(0, u32_type()), integer(1), u32_type()),
            },
        ],
    };
    let lowered = try_lower(
        body,
        vec![
            signature(vec![u32_type()], None),
            signature(Vec::new(), None),
        ],
        vec![returns_normally(), returns_normally()],
    )
    .unwrap();
    assert!(
        obligations(&lowered.tables)
            .iter()
            .any(|kind| matches!(kind, ObligationKind::OperationSafety { .. }))
    );
    assert!(matches!(
        block(&lowered.machine, 1).terminator,
        Terminator::ReturnUnit { .. }
    ));
    assert!(lowered.sources.unreachable.is_empty());
}

/// A call that never returns with only an erased binding after it has no
/// unreachable executable statement, so nothing is recorded: the warning is
/// issued "at the first unreachable executable statement".
#[test]
fn an_erased_binding_after_a_call_that_never_returns_is_not_reported() {
    let body = Body {
        assembly_target_requirement: Default::default(),
        slots: scalars(vec![u32_type()]),
        statements: vec![
            Statement::discard(call(2, Vec::new(), None)),
            Statement::Witness {
                slot: 0,
                term: integer(0),
            },
        ],
    };
    let lowered = try_lower(
        body,
        vec![
            signature(Vec::new(), None),
            no_return_signature(signature(Vec::new(), None)),
        ],
        vec![returns_normally(), never_returns()],
    )
    .unwrap();
    assert!(lowered.sources.unreachable.is_empty());
}

/// A Build selection's designated operands stand beside a call of the
/// toolchain's selection protocol, which is a boundary. Lowering refuses a
/// body that puts them on a machine call instead of dropping them: no
/// operation of the lowered form would hand them to the Build host.
#[test]
fn designated_operands_on_a_machine_call_are_refused() {
    // machine 1() { f() }, with `f()` claiming to be a Build selection.
    let mut selection = call(2, Vec::new(), None);
    let ExpressionKind::Call { designated, .. } = &mut selection.kind else {
        unreachable!()
    };
    *designated = Some(crate::body::DesignatedOperands {
        request: arena::Handle::invalid(),
        selecting: id(1),
        readiness: None,
    });
    let twin = |statement| {
        try_lower(
            Body {
                assembly_target_requirement: Default::default(),
                slots: Vec::new(),
                statements: vec![Statement::discard(statement)],
            },
            vec![signature(Vec::new(), None), signature(Vec::new(), None)],
            vec![returns_normally(), returns_normally()],
        )
    };
    let refusal = twin(selection).unwrap_err();
    assert!(
        refusal
            .detail
            .ends_with("designated operands on a call that is no boundary call"),
        "{}",
        refusal.detail
    );
    // The same call with no designated operands lowers, and records none.
    let lowered = twin(call(2, Vec::new(), None)).unwrap();
    assert!(lowered.designated.is_empty());
}

/// `ensures result == 7` on `machine(x: u32) -> u32`: the result
/// pseudo-value is value 2, right after the formal, with its own row; the
/// clause names it and every exit owes the guarantee.
#[test]
fn ensures_over_result_name_the_result_pseudo_value() {
    let result = ScalarTerm::Value {
        id: id(2),
        scalar_type: u32_type(),
    };
    let seven = ScalarTerm::Integer {
        scalar_type: IntegerType::new(IntegerSign::Unsigned, 32).unwrap(),
        value: IntegerValue::Unsigned(7),
    };
    let clause = Proposition::Equal(result, seven);
    let body = Body {
        assembly_target_requirement: Default::default(),
        slots: scalars(vec![u32_type()]),
        statements: vec![returns(integer(7))],
    };
    let (machine, tables) = lower(
        body,
        vec![Signature {
            ensures: vec![clause.clone()],
            ..signature(vec![u32_type()], Some(u32_type()))
        }],
    );
    let terminal_psi::TerminalMachineResult::Scalar(declared) = machine.result else {
        panic!("a scalar machine")
    };
    assert_eq!(declared.id, id::<ValueId>(2));
    let row = tables.values.get(declared.id).unwrap();
    assert_eq!(
        (row.origin, row.scalar_type),
        (ValueOrigin::MachineResult, u32_type())
    );
    let [contract] = machine.contract.ensures.as_slice() else {
        panic!("one clause")
    };
    assert_eq!(contract.proposition, clause);
    // The clause carries its published identity; the one return edge owes a
    // guarantee that names it.
    assert_eq!(
        tables.obligations.get(contract.obligation).unwrap().kind,
        ObligationKind::PublishedGuarantee { clause: 0 }
    );
    assert!(tables.obligations.iter().any(|(_, row)| {
        row.kind
            == ObligationKind::NormalGuarantee {
                exit: id(1),
                clause: 0,
                published: contract.obligation,
            }
    }));
    // The literal 7 is the first body value, after the result.
    assert_eq!(
        tables.values.get(id(3)).unwrap().origin,
        ValueOrigin::Operation(id(1))
    );
}

/// A machine publishes what it may do: an authored ceiling as written, none
/// for a public body without a clause, and for a private body without one
/// each cause its body may reach, as `Truth`. A body whose every path crashes
/// has no normal completion.
#[test]
fn outcomes_follow_the_ceiling_or_the_body() {
    use crate::body::outcome::outcomes;
    // machine 1 calls 2; 2 is `{ crash Trap; }`.
    let caller = Body {
        assembly_target_requirement: Default::default(),
        slots: Vec::new(),
        statements: vec![Statement::discard(call(2, Vec::new(), None))],
    };
    let crashing = Body {
        assembly_target_requirement: Default::default(),
        slots: Vec::new(),
        statements: vec![crash_arm(None, CrashCause::Trap)],
    };
    let run = |first: CrashCeiling, second: CrashCeiling| {
        let mut bodies: IdTable<MachineId, Body> = IdTable::default();
        bodies.push(caller.clone());
        bodies.push(crashing.clone());
        let mut signatures: IdTable<MachineId, Signature> = IdTable::default();
        for crashes in [first, second] {
            signatures.push(Signature {
                reaches: crate::Ceiling::Inferred,
                invokes: crate::Ceiling::Inferred,
                crashes,
                ..signature(Vec::new(), None)
            });
        }
        let table = outcomes(
            &bodies,
            crate::body::Signatures {
                theorems: &[],
                declarations: &IdTable::default(),
                declaration_aliases: None,
                binder_crash_relaxations: None,
                machines: &signatures,
                boundaries: &crate::declare::boundaries::BoundaryNamespace::default(),
            },
            &[],
            &[],
            &crate::callables::CallableNamespace::default(),
            None,
            &Default::default(),
            &crate::components::discover(&bodies).unwrap(),
        )
        .unwrap();
        [1, 2].map(|raw| table.get(id(raw)).unwrap().clone())
    };
    let [caller_outcome, callee_outcome] = run(CrashCeiling::Inferred, CrashCeiling::Inferred);
    assert_eq!(
        callee_outcome,
        Outcome {
            operational: [false; 2],
            completes_normally: false,
            service_reach: Vec::new(),
            synchronous_entries: Vec::new(),
            crash_routes: routes(&[CrashCause::Trap]),
        }
    );
    assert!(caller_outcome.completes_normally);
    assert_eq!(caller_outcome.crash_routes, callee_outcome.crash_routes);
    let [caller_outcome, callee_outcome] = run(
        CrashCeiling::Authored(routes(&[CrashCause::Abort])),
        CrashCeiling::Authored(Vec::new()),
    );
    assert!(callee_outcome.crash_routes.is_empty());
    assert_eq!(caller_outcome.crash_routes, routes(&[CrashCause::Abort]));
}

/// An authored `crashes none` is a promise, not a request to infer: a body
/// publishes no route whether or not structure reaches a crash, by its own
/// `crash` statement or through a callee's route. What it reaches is then
/// owed as coverage by no route, which terminal-psi-to-terminal-psi decides.
#[test]
fn a_body_that_declares_crashes_none_publishes_no_route() {
    use crate::body::outcome::outcomes;
    let run = |statements: Vec<Statement>, callee_statements: Vec<Statement>| {
        let mut bodies: IdTable<MachineId, Body> = IdTable::default();
        let mut signatures: IdTable<MachineId, Signature> = IdTable::default();
        for (statements, crashes) in [
            (statements, CrashCeiling::DeclaredNone),
            (callee_statements, CrashCeiling::Inferred),
        ] {
            bodies.push(Body {
                assembly_target_requirement: Default::default(),
                slots: Vec::new(),
                statements,
            });
            signatures.push(Signature {
                reaches: crate::Ceiling::Inferred,
                invokes: crate::Ceiling::Inferred,
                crashes,
                ..signature(Vec::new(), None)
            });
        }
        outcomes(
            &bodies,
            crate::body::Signatures {
                theorems: &[],
                declarations: &IdTable::default(),
                declaration_aliases: None,
                binder_crash_relaxations: None,
                machines: &signatures,
                boundaries: &crate::declare::boundaries::BoundaryNamespace::default(),
            },
            &[],
            &[],
            &crate::callables::CallableNamespace::default(),
            None,
            &Default::default(),
            &crate::components::discover(&bodies).unwrap(),
        )
        .map(|table| table.get(id(1)).unwrap().clone())
    };
    let quiet = || Vec::new();
    let crashing = || vec![crash_arm(None, CrashCause::Trap)];
    let calls = || vec![Statement::discard(call(2, Vec::new(), None))];

    assert_eq!(run(quiet(), quiet()).unwrap(), returns_normally());
    assert_eq!(run(calls(), quiet()).unwrap(), returns_normally());
    // A direct crash ends this body. A call whose contract admits return
    // keeps its continuation, even when its body always crashes.
    let never_returns = Outcome {
        operational: [false; 2],
        completes_normally: false,
        service_reach: Vec::new(),
        synchronous_entries: Vec::new(),
        crash_routes: Vec::new(),
    };
    assert_eq!(run(crashing(), quiet()).unwrap(), never_returns);
    assert_eq!(run(calls(), crashing()).unwrap(), returns_normally());
}

/// The right operand of `&&` or `||` may be skipped, so a short-circuit whose
/// right operand never returns still completes; its causes stay published.
#[test]
fn a_skipped_operand_cannot_end_the_machine() {
    use crate::body::outcome::outcomes;
    // machine 1(a: bool) -> bool { a && f() }  with f = `{ crash Trap; }`
    let caller = Body {
        assembly_target_requirement: Default::default(),
        slots: scalars(vec![ScalarType::Boolean]),
        statements: vec![returns(expression(
            ExpressionKind::ShortCircuit {
                conjunction: true,
                left: Box::new(boolean_slot(0)),
                right: Box::new(call(2, Vec::new(), Some(ScalarType::Boolean))),
            },
            Some(ScalarType::Boolean),
        ))],
    };
    let crashing = Body {
        assembly_target_requirement: Default::default(),
        slots: Vec::new(),
        statements: vec![crash_arm(None, CrashCause::Trap)],
    };
    let mut bodies: IdTable<MachineId, Body> = IdTable::default();
    bodies.push(caller);
    bodies.push(crashing);
    let mut signatures: IdTable<MachineId, Signature> = IdTable::default();
    signatures.push(Signature {
        reaches: crate::Ceiling::Inferred,
        invokes: crate::Ceiling::Inferred,
        crashes: CrashCeiling::Inferred,
        termination: Termination::Silent,
        ranking: None,
        ..signature(vec![ScalarType::Boolean], Some(ScalarType::Boolean))
    });
    signatures.push(Signature {
        reaches: crate::Ceiling::Inferred,
        invokes: crate::Ceiling::Inferred,
        crashes: CrashCeiling::Inferred,
        termination: Termination::Silent,
        ranking: None,
        ..no_return_signature(signature(Vec::new(), Some(ScalarType::Boolean)))
    });
    let table = outcomes(
        &bodies,
        crate::body::Signatures {
            theorems: &[],
            declarations: &IdTable::default(),
            declaration_aliases: None,
            binder_crash_relaxations: None,
            machines: &signatures,
            boundaries: &crate::declare::boundaries::BoundaryNamespace::default(),
        },
        &[],
        &[],
        &crate::callables::CallableNamespace::default(),
        None,
        &Default::default(),
        &crate::components::discover(&bodies).unwrap(),
    )
    .unwrap();
    assert_eq!(
        table.get(id(1)).unwrap(),
        &Outcome {
            operational: [false; 2],
            completes_normally: true,
            service_reach: Vec::new(),
            synchronous_entries: Vec::new(),
            crash_routes: routes(&[CrashCause::Trap]),
        }
    );
}

/// One statement of a generated unit body for the outcome settling tests.
#[derive(Clone, Copy, Debug)]
enum Step {
    /// `f();` for machine `f`.
    Call(u64),
    /// A guarded terminal arm whose target calls machine `f`.
    Tail(u64),
    /// An unguarded terminal arm whose target calls machine `f`.
    Return(u64),
    /// A crash arm, guarded or not.
    Crash(bool, CrashCause),
    /// A call of a boundary with no signature, refused when reached.
    Refuse,
}

/// The table `outcomes` settles callee-first and the one whole-program rounds
/// reach, with the body walks each took.
type Settled = (
    terminal_check_tables::Checked<IdTable<MachineId, Outcome>>,
    usize,
    terminal_check_tables::Checked<IdTable<MachineId, Outcome>>,
    usize,
);

fn settle_both(
    program: &[Vec<Step>],
    crashes: &[CrashCeiling],
    requirements: &[MachineId],
    local: Option<&[MachineId]>,
) -> Settled {
    let yes = || expression(ExpressionKind::Boolean(true), Some(ScalarType::Boolean));
    let mut bodies: IdTable<MachineId, Body> = IdTable::default();
    let mut signatures: IdTable<MachineId, Signature> = IdTable::default();
    for (steps, crashes) in program.iter().zip(crashes) {
        let statements = steps
            .iter()
            .map(|step| match *step {
                Step::Call(callee) => Statement::discard(call(callee, Vec::new(), None)),
                Step::Tail(callee) => Statement::Arm {
                    guard: ArmGuard::When(yes()),
                    target: Target::Value(call(callee, Vec::new(), None)),
                    source: nowhere(),
                },
                Step::Return(callee) => returns(call(callee, Vec::new(), None)),
                Step::Crash(guarded, cause) => crash_arm(guarded.then(yes), cause),
                Step::Refuse => Statement::discard(expression(
                    ExpressionKind::Call {
                        callee: crate::body::CallTarget::Boundary {
                            boundary: id(1),
                            installed_interrupt: None,
                        },
                        arguments: Vec::new(),
                        designated: None,
                        required_contract: None,
                        static_reach_binding: None,
                        static_reach_arguments: Vec::new(),
                        forwarded_binders: Vec::new(),
                        proof_arguments: Vec::new(),
                    },
                    None,
                )),
            })
            .collect();
        bodies.push(Body {
            assembly_target_requirement: Default::default(),
            slots: Vec::new(),
            statements,
        });
        signatures.push(Signature {
            crashes: crashes.clone(),
            ..signature(Vec::new(), None)
        });
    }
    let signatures = crate::body::Signatures {
        theorems: &[],
        declarations: &IdTable::default(),
        declaration_aliases: None,
        binder_crash_relaxations: None,
        machines: &signatures,
        boundaries: &crate::declare::boundaries::BoundaryNamespace::default(),
    };
    let run = |by_rounds| {
        crate::body::outcome::counted_outcomes(
            &bodies,
            signatures,
            requirements,
            local,
            &Default::default(),
            by_rounds,
        )
    };
    let split =
        |result: terminal_check_tables::Checked<(IdTable<MachineId, Outcome>, usize)>| match result
        {
            Ok((table, visits)) => (Ok(table), visits),
            Err(refusal) => (Err(refusal), 0),
        };
    let (settled, settled_visits) = split(run(false));
    let (rounds, round_visits) = split(run(true));
    (settled, settled_visits, rounds, round_visits)
}

/// Settling outcomes callee-first over the call components gives the table
/// whole-program rounds give, on acyclic chains in either declaration order,
/// self and mutual recursion, continuations a callee makes reachable only once
/// it is found to complete, authored ceilings, requirements and source-unit
/// limits on body-derived non-return. Every generated program of five machines
/// is compared, then the named shapes are checked against what they mean.
#[test]
fn callee_first_outcomes_agree_with_whole_program_rounds() {
    let inferred = |count| vec![CrashCeiling::Inferred; count];
    let mut seed = 0x9e37_79b9_7f4a_7c15u64;
    let mut next = |bound: u64| {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed % bound
    };
    let mut compared = 0;
    for _ in 0..4000 {
        let count = 1 + next(5);
        let mut program = Vec::new();
        let mut crashes = Vec::new();
        let mut requirements = Vec::new();
        let mut local = Vec::new();
        for machine in 1..=count {
            let requirement = next(8) == 0;
            let steps = if requirement {
                requirements.push(id(machine));
                Vec::new()
            } else {
                (0..next(4))
                    .map(|_| match next(12) {
                        0..=3 => Step::Call(1 + next(count)),
                        4 | 5 => Step::Tail(1 + next(count)),
                        6 | 7 => Step::Return(1 + next(count)),
                        8 => Step::Refuse,
                        cause => Step::Crash(
                            cause != 9,
                            if cause % 2 == 0 {
                                CrashCause::Trap
                            } else {
                                CrashCause::Abort
                            },
                        ),
                    })
                    .collect()
            };
            program.push(steps);
            crashes.push(match next(6) {
                0 => CrashCeiling::Authored(routes(&[CrashCause::Abort])),
                1 => CrashCeiling::DeclaredNone,
                _ => CrashCeiling::Inferred,
            });
            if next(3) != 0 {
                local.push(id(machine));
            }
        }
        let local = (next(4) != 0).then_some(local.as_slice());
        let (settled, settled_visits, rounds, round_visits) =
            settle_both(&program, &crashes, &requirements, local);
        match (&settled, &rounds) {
            (Ok(settled), Ok(rounds)) => {
                assert_eq!(settled, rounds, "{program:?} {crashes:?} {local:?}");
                assert!(settled_visits <= round_visits, "{program:?}");
                compared += 1;
            }
            (Err(_), Err(_)) => {}
            _ => panic!("{program:?}: {settled:?} against {rounds:?}"),
        }
    }
    assert!(compared > 1000, "{compared} programs settled");

    let rows = |result: &terminal_check_tables::Checked<IdTable<MachineId, Outcome>>| {
        result
            .as_ref()
            .unwrap()
            .iter()
            .map(|(_, outcome)| (outcome.completes_normally, outcome.crash_routes.clone()))
            .collect::<Vec<_>>()
    };
    let trap = || routes(&[CrashCause::Trap]);
    let abort = || routes(&[CrashCause::Abort]);

    // An acyclic chain whose last link may trap: every machine completes and
    // publishes the trap, walked once each in either declaration order.
    let chain = |caller_first: bool| {
        let mut program: Vec<_> = (1..=6)
            .map(|machine| {
                if machine == 6 {
                    vec![Step::Crash(true, CrashCause::Trap)]
                } else {
                    vec![Step::Call(machine + 1)]
                }
            })
            .collect();
        if !caller_first {
            program.reverse();
            for steps in &mut program {
                for step in steps {
                    if let Step::Call(callee) = step {
                        *callee = 7 - *callee;
                    }
                }
            }
        }
        settle_both(&program, &inferred(6), &[], None)
    };
    for caller_first in [true, false] {
        let (settled, visits, rounds, _) = chain(caller_first);
        assert_eq!(rows(&settled), vec![(true, trap()); 6]);
        assert_eq!(settled, rounds);
        assert_eq!(visits, 6);
    }

    // A recursive call can return under its published contract. The machine
    // with a conditional crash also contributes its declared cause.
    let (settled, _, rounds, _) = settle_both(
        &[
            vec![Step::Return(1)],
            vec![Step::Tail(2), Step::Crash(true, CrashCause::Abort)],
        ],
        &inferred(2),
        &[],
        None,
    );
    assert_eq!(rows(&settled), vec![(true, Vec::new()), (true, abort())]);
    assert_eq!(settled, rounds);

    // Mutually recursive machines publish ordinary returns, so the caller's
    // subsequent unconditional crash contributes its route.
    let (settled, _, rounds, _) = settle_both(
        &[
            vec![Step::Return(2)],
            vec![Step::Return(1)],
            vec![Step::Call(1), Step::Crash(false, CrashCause::Trap)],
        ],
        &inferred(3),
        &[],
        None,
    );
    assert_eq!(
        rows(&settled),
        vec![(true, Vec::new()), (true, Vec::new()), (false, trap())]
    );
    assert_eq!(settled, rounds);

    // A continuation becomes reachable once its earlier callee is found to
    // complete: machine 1 reaches machine 3's trap only through machine 2.
    let (settled, _, rounds, _) = settle_both(
        &[
            vec![Step::Call(2), Step::Call(3)],
            vec![Step::Tail(2)],
            vec![Step::Crash(true, CrashCause::Trap)],
        ],
        &inferred(3),
        &[],
        None,
    );
    assert_eq!(
        rows(&settled),
        vec![(true, trap()), (true, Vec::new()), (true, trap())]
    );
    assert_eq!(settled, rounds);
}

#[test]
fn outcomes_propagate_around_a_long_call_cycle() {
    let mut program: Vec<_> = (2..=257).map(|callee| vec![Step::Call(callee)]).collect();
    program.push(vec![Step::Crash(true, CrashCause::Trap), Step::Call(1)]);
    let ceilings = vec![CrashCeiling::Inferred; program.len()];
    let (settled, visits, rounds, round_visits) = settle_both(&program, &ceilings, &[], None);
    let settled = settled.unwrap();
    assert_eq!(settled, rounds.unwrap());
    assert!(visits < round_visits);
    let expected = routes(&[CrashCause::Trap]);
    assert!(
        settled
            .values()
            .all(|outcome| outcome.crash_routes == expected)
    );
}

/// Among bodies that refuse, the lowest machine is named. The first machine's
/// refused instruction remains reachable through an ordinary call in either walk.
#[test]
fn the_lowest_refusing_machine_is_named() {
    let (settled, _, rounds, _) = settle_both(
        &[
            vec![Step::Call(2), Step::Refuse],
            Vec::new(),
            vec![Step::Refuse],
        ],
        &[
            CrashCeiling::Inferred,
            CrashCeiling::Inferred,
            CrashCeiling::Inferred,
        ],
        &[],
        None,
    );
    let machine = |raw| terminal_check_tables::RefusalSite::from(id::<MachineId>(raw));
    assert_eq!(settled.unwrap_err().site, machine(1));
    assert_eq!(rounds.unwrap_err().site, machine(1));
}

/// A chain declared caller before callee settled one link per whole-program
/// round, walking every body each round; callee-first walks each body once,
/// and a cycle walks only its members again.
#[test]
fn outcome_settling_walks_each_acyclic_body_once() {
    let count = 512;
    let mut program: Vec<_> = (1..count)
        .map(|machine| vec![Step::Call(machine + 1)])
        .collect();
    program.push(vec![Step::Crash(true, CrashCause::Trap)]);
    let (settled, visits, rounds, round_visits) = settle_both(
        &program,
        &vec![CrashCeiling::Inferred; count as usize],
        &[],
        None,
    );
    assert_eq!(settled, rounds);
    assert_eq!(visits, count as usize);
    // One round per link, then one that finds nothing changed.
    assert_eq!(round_visits, (count as usize + 1) * count as usize);
    // A two-machine cycle at the bottom of the chain is the only part
    // walked again.
    program.push(vec![
        Step::Tail(count),
        Step::Crash(true, CrashCause::Abort),
    ]);
    program[count as usize - 1] = vec![Step::Tail(count + 1), Step::Crash(true, CrashCause::Trap)];
    let (settled, visits, rounds, round_visits) = settle_both(
        &program,
        &vec![CrashCeiling::Inferred; count as usize + 1],
        &[],
        None,
    );
    assert_eq!(settled, rounds);
    assert!(visits <= count as usize + 4, "{visits} body walks");
    eprintln!(
        "chain of {count}: callee-first {visits} body walks, whole-program rounds {round_visits}"
    );
}

// Records by structure. `Point { x: u32, y: u32 }` is record 1 with fields 1
// and 2; `Line { from: Point, to: Point }` is record 2 with fields 3 and 4.

use semantic_vocabulary::{
    CanonicalStructuralPathSegment, PlaceId, StructuralFieldId, StructuralPlaceKind,
    StructuralTypeId,
};
use terminal_check_tables::ExactPlaceId;
use terminal_psi::{RecordFieldValue, StructuralAccess, StructuralArgument};

use crate::body::{RecordField, RecordType};

fn point() -> ValueType {
    ValueType::record(id(1))
}

fn line() -> ValueType {
    ValueType::record(id(2))
}

fn records() -> IdTable<StructuralTypeId, RecordType> {
    let field = |raw, spelled: &str, value_type| RecordField {
        id: id(raw),
        identity: spelled.to_owned(),
        value_type,
        byte_predicates: semantic_vocabulary::ByteSequencePredicateSet::EMPTY,
    };
    let mut records = IdTable::default();
    records.push(RecordType {
        multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
        cleanup: None,
        identity: String::from("Point"),
        shape: crate::StorageShape::Record(vec![
            field(1, "x", ValueType::Scalar(u32_type(), Qualification::NONE)),
            field(2, "y", ValueType::Scalar(u32_type(), Qualification::NONE)),
        ]),
        requires: Vec::new(),
        authored_layout: None,
        has_erased_lifetimes: false,
        erased: Vec::new(),
    });
    records.push(RecordType {
        multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
        cleanup: None,
        identity: String::from("Line"),
        shape: crate::StorageShape::Record(vec![
            field(3, "from", point()),
            field(4, "to", point()),
        ]),
        requires: Vec::new(),
        authored_layout: None,
        has_erased_lifetimes: false,
        erased: Vec::new(),
    });
    records
}

fn of_type(kind: ExpressionKind, result: ValueType) -> Expression {
    Expression {
        call_context: None,
        kind,
        result: Some(result),
        source: nowhere(),
    }
}

fn place(slot: usize, value_type: ValueType) -> Expression {
    of_type(ExpressionKind::Slot(slot), value_type)
}

fn member(base: Expression, field: usize, result: ValueType) -> Expression {
    of_type(
        ExpressionKind::Field {
            base: Box::new(base),
            field,
        },
        result,
    )
}

fn literal(fields: Vec<(usize, Expression)>, result: ValueType) -> Expression {
    of_type(
        ExpressionKind::Record {
            mutable_omission: None,
            package_witnesses: Vec::new(),
            fields,
            erased: Vec::new(),
        },
        result,
    )
}

fn bind(slot: usize, value: Expression) -> Statement {
    Statement::Bind { slot, value }
}

fn shaped(parameters: Vec<ValueType>, result: Option<ValueType>) -> Signature {
    Signature {
        operational: Default::default(),
        parameters,
        erased: Vec::new(),
        result,
        ..signature(Vec::new(), None)
    }
}

/// Lowers machine 1 over `Point` and `Line`, every machine returning
/// normally with no crash route.
/// A lowered machine's tables, with the write log lowering kept beside them
/// (`lower::places::WriteRow`). The log is lowering scratch and not part of
/// `MachineTables`, so only these tests see it.
struct LoweredTables {
    tables: MachineTables,
    writes: Vec<crate::lower::places::WriteRow>,
}

impl std::ops::Deref for LoweredTables {
    type Target = MachineTables;

    fn deref(&self) -> &MachineTables {
        &self.tables
    }
}

/// The machine and its tables with the write log, once they agree.
fn with_writes(lowered: crate::lower::Lowered) -> (TerminalMachine, LoweredTables) {
    assert_module_and_tables_agree(&lowered.machine, &lowered.tables);
    let tables = LoweredTables {
        tables: lowered.tables,
        writes: lowered.writes,
    };
    (lowered.machine, tables)
}

fn lower_places(body: Body, signatures: Vec<Signature>) -> (TerminalMachine, LoweredTables) {
    let mut signature_table: IdTable<MachineId, Signature> = IdTable::default();
    let mut outcome_table: IdTable<MachineId, Outcome> = IdTable::default();
    for signature in signatures {
        signature_table.push(signature);
        outcome_table.push(returns_normally());
    }
    with_writes(lower_records(body, &signature_table, &outcome_table, &records()).unwrap())
}

/// The place reached from root `root` by `fields`, which must be interned.
fn projected(tables: &MachineTables, root: PlaceId, fields: &[u64]) -> ExactPlaceId {
    let mut place = *tables.roots.get(root).unwrap();
    for field in fields {
        let segment = Segment::Field(id::<StructuralFieldId>(*field));
        place = tables
            .places
            .get(place)
            .unwrap()
            .child(&tables.places, segment)
            .unwrap();
    }
    place
}

/// Every write to `place`, as its content and the operation it follows.
fn written(tables: &LoweredTables, place: ExactPlaceId) -> Vec<(Content, ProgramPoint)> {
    tables
        .writes
        .iter()
        .filter(|write| write.place == place)
        .map(|write| (write.content, write.at))
        .collect()
}

fn produced(operation: &terminal_psi::Operation) -> PlaceId {
    operation.result.as_structural().unwrap().place
}

#[test]
fn a_record_literal_evaluates_its_operands_in_authored_order_then_establishes_once() {
    // make() -> Point { Point { y: g(), x: 3 } }: `y`'s operand is authored
    // first, so the call runs before the constant, and the establishment
    // comes after both with its roster in declaration order.
    let body = Body {
        assembly_target_requirement: Default::default(),
        slots: Vec::new(),
        statements: vec![returns(literal(
            vec![(1, call(2, Vec::new(), Some(u32_type()))), (0, integer(3))],
            point(),
        ))],
    };
    let (machine, tables) = lower_places(
        body,
        vec![
            shaped(Vec::new(), Some(point())),
            signature(Vec::new(), Some(u32_type())),
        ],
    );
    let entry = block(&machine, 1);
    let [called, constant, established] = entry.operations.as_slice() else {
        panic!("three operations");
    };
    assert!(matches!(called.kind, OperationKind::Call { .. }));
    assert!(matches!(
        constant.kind,
        OperationKind::IntegerConstant { .. }
    ));
    let y = called.result.scalar().unwrap().id;
    let x = constant.result.scalar().unwrap().id;
    let OperationKind::EstablishRecord { fields } = &established.kind else {
        panic!("establishment");
    };
    let roster: Vec<_> = fields
        .iter()
        .map(|field| match field.value {
            RecordFieldValue::Scalar {
                value,
                range_obligation: None,
            } => (field.field, value),
            _ => panic!("plain scalar initializer"),
        })
        .collect();
    assert_eq!(roster, [(id(1), x), (id(2), y)]);
    // The machine's result place is root 1; the literal is the root its
    // operation produced, and the machine returns that root.
    let root = produced(established);
    assert_eq!(
        machine
            .structural_places
            .iter()
            .map(|place| place.kind)
            .collect::<Vec<_>>(),
        [
            StructuralPlaceKind::Result,
            StructuralPlaceKind::OperationResult {
                producer: established.id,
                structural_type: id(1),
            },
        ]
    );
    assert!(matches!(
        entry.terminator,
        Terminator::ReturnStructural { source, .. } if source == root
    ));
    // One write per scalar leaf, the operand itself, after the operation.
    let after = ProgramPoint::AfterOperation(established.id);
    assert_eq!(
        written(&tables, projected(&tables, root, &[1])),
        [(Content::Value(x), after)]
    );
    assert_eq!(
        written(&tables, projected(&tables, root, &[2])),
        [(Content::Value(y), after)]
    );
    assert_eq!(tables.writes.len(), 2);
    assert!(tables.obligations.is_empty());
}

#[test]
fn a_nested_read_interns_one_place_per_projection_and_reuses_it() {
    // far(l: Line) -> u32 { l.to.y & l.to.y }
    let read = || member(member(place(0, line()), 1, point()), 1, u32_type().into());
    let body = Body {
        assembly_target_requirement: Default::default(),
        slots: vec![line()],
        statements: vec![returns(strict(
            Strict::BitwiseAnd,
            read(),
            read(),
            u32_type(),
        ))],
    };
    let (machine, tables) = lower_places(body, vec![shaped(vec![line()], Some(u32_type().into()))]);
    let formal = machine.structural_parameters[0].place;
    assert_eq!(
        machine.parameter_order,
        [terminal_psi::BoundaryParameterKind::Structural]
    );
    assert!(machine.parameters.is_empty());
    let reads: Vec<_> = block(&machine, 1)
        .operations
        .iter()
        .filter_map(|operation| match &operation.kind {
            OperationKind::PrimitiveScalarRead { source, path } => Some((*source, path.clone())),
            _ => None,
        })
        .collect();
    // Both reads name the whole formal and complete `to.y` projection.
    // The declared identity table places `to` at 5 and `y` at 2.
    let expected = (
        formal,
        vec![
            terminal_psi::StructuralPathSegment::Field(terminal_psi::TerminalIdentityIndex(5)),
            terminal_psi::StructuralPathSegment::Field(terminal_psi::TerminalIdentityIndex(2)),
        ],
    );
    assert_eq!(reads, [expected.clone(), expected]);
    // The root, `l.to` and `l.to.y`: three places for two reads.
    assert_eq!(tables.places.len(), 3);
    let to = projected(&tables, formal, &[4]);
    let leaf = projected(&tables, formal, &[4, 2]);
    assert_eq!(
        tables.places.get(leaf).unwrap().origin,
        PlaceOrigin::Projection {
            parent: to,
            segment: Segment::Field(id(2)),
        }
    );
    // What a formal holds at entry is not a write: it is one value per leaf,
    // minted at the first read and shared by the second.
    assert!(tables.writes.is_empty());
    let entry_contents: Vec<_> = tables
        .values
        .iter()
        .filter_map(|(value, row)| match row.origin {
            ValueOrigin::StorageContent { place, after: None } => {
                Some((value, place, row.scalar_type))
            }
            _ => None,
        })
        .collect();
    assert_eq!(entry_contents.len(), 1);
    assert_eq!(
        (entry_contents[0].1, entry_contents[0].2),
        (leaf, u32_type())
    );
    // A record formal takes no value identity: with no scalar formal the
    // result pseudo-value is value 1.
    assert_eq!(
        tables.values.get(id(1)).unwrap().origin,
        ValueOrigin::MachineResult
    );
}

#[test]
fn a_whole_copy_logs_one_row_on_its_fresh_root_and_names_its_source() {
    // f(a: u32, p: Point) -> u32 {
    //     let q = Point { x: a, y: 7 };  let r = q;   // a copy of values
    //     let s = p;                                   // of entry contents
    //     let t = g();  let u = t;                     // of unknown contents
    //     r.x
    // }
    let body = Body {
        assembly_target_requirement: Default::default(),
        slots: vec![
            u32_type().into(),
            point(),
            point(),
            point(),
            point(),
            point(),
            point(),
        ],
        statements: vec![
            bind(
                2,
                literal(vec![(0, slot(0, u32_type())), (1, integer(7))], point()),
            ),
            bind(3, place(2, point())),
            bind(4, place(1, point())),
            bind(
                5,
                of_type(
                    ExpressionKind::Call {
                        callee: id::<MachineId>(2).into(),
                        arguments: Vec::new(),
                        designated: None,
                        required_contract: None,
                        static_reach_binding: None,
                        static_reach_arguments: Vec::new(),
                        forwarded_binders: Vec::new(),
                        proof_arguments: Vec::new(),
                    },
                    point(),
                ),
            ),
            bind(6, place(5, point())),
            returns(member(place(3, point()), 0, u32_type().into())),
        ],
    };
    let (machine, tables) = lower_places(
        body,
        vec![
            shaped(vec![u32_type().into(), point()], Some(u32_type().into())),
            shaped(Vec::new(), Some(point())),
        ],
    );
    let operations = &block(&machine, 1).operations;
    let kinds: Vec<_> = operations
        .iter()
        .map(|operation| match &operation.kind {
            OperationKind::IntegerConstant { .. } => "constant",
            OperationKind::EstablishRecord { .. } => "establish",
            OperationKind::StructuralLeafCopy { path, .. } if path.is_empty() => "copy",
            OperationKind::CallStructuralWithScalarArguments { .. } => "call",
            OperationKind::PrimitiveScalarRead { .. } => "read",
            other => panic!("unexpected operation {other:?}"),
        })
        .collect();
    assert_eq!(
        kinds,
        [
            "constant",
            "establish",
            "copy",
            "copy",
            "call",
            "copy",
            "read"
        ]
    );
    let a: ValueId = id(1);
    let seven = operations[0].result.scalar().unwrap().id;
    let formal = machine.structural_parameters[0].place;
    let (q, r, s, t, u) = (
        produced(&operations[1]),
        produced(&operations[2]),
        produced(&operations[3]),
        produced(&operations[4]),
        produced(&operations[5]),
    );
    let copy_source = |operation: &terminal_psi::Operation| match &operation.kind {
        OperationKind::StructuralLeafCopy { source, .. } => *source,
        other => panic!("copy expected, found {other:?}"),
    };
    assert_eq!(
        [&operations[2], &operations[3], &operations[5]].map(copy_source),
        [q, formal, t]
    );
    let after = |position: usize| ProgramPoint::AfterOperation(operations[position].id);
    // Lowering does not say what a copy's leaves hold: it would have to
    // ask what the source holds at that point, which only the graph answers
    // (the checker resolves it; `terminal-psi-to-terminal-psi`, `places`). Each copy
    // logs one row on its fresh root, and its operation names the source.
    let root = |place| *tables.roots.get(place).unwrap();
    let _ = (a, seven);
    for (copy, position) in [(r, 2), (s, 3), (u, 5)] {
        assert_eq!(
            written(&tables, root(copy)),
            [(Content::Overwritten, after(position))]
        );
        for leaf in &tables.places.get(root(copy)).unwrap().children {
            assert!(written(&tables, *leaf).is_empty());
        }
    }
    // Copying the formal names its storage, so each of its leaves has its
    // one entry content value, minted for that leaf and never written there.
    for field in [1, 2] {
        let leaf = projected(&tables, formal, &[field]);
        assert!(written(&tables, leaf).is_empty());
        let values = tables.values.iter().filter(|(_, row)| {
            row.origin
                == ValueOrigin::StorageContent {
                    place: leaf,
                    after: None,
                }
        });
        assert_eq!(values.count(), 1);
    }
    // A call's record result has no value identity: nothing is invented.
    assert_eq!(
        written(&tables, root(t)),
        [(Content::Overwritten, after(4))]
    );
    // The read names `r`'s root directly; a local has no place of its own.
    assert!(matches!(
        &operations[6].kind,
        OperationKind::PrimitiveScalarRead { source, path }
            if *source == r && path.as_slice() == [terminal_psi::StructuralPathSegment::Field(terminal_psi::TerminalIdentityIndex(1))]
    ));
}

#[test]
fn a_record_argument_is_passed_whole_and_owned_and_its_home_is_retired() {
    // f(p: Point) -> u32 { g(p, 5) }, with g(Point, u32) -> u32.
    let body = Body {
        assembly_target_requirement: Default::default(),
        slots: vec![point()],
        statements: vec![returns(call(
            2,
            vec![place(0, point()), integer(5)],
            Some(u32_type()),
        ))],
    };
    let (machine, tables) = lower_places(
        body,
        vec![
            shaped(vec![point()], Some(u32_type().into())),
            shaped(vec![point(), u32_type().into()], Some(u32_type().into())),
        ],
    );
    let entry = block(&machine, 1);
    let [copied, constant, called] = entry.operations.as_slice() else {
        panic!("three operations");
    };
    // Passing by value copies the formal into a root nothing else names.
    let formal = machine.structural_parameters[0].place;
    let argument = produced(copied);
    assert!(matches!(
        &copied.kind,
        OperationKind::StructuralLeafCopy { source, path } if *source == formal && path.is_empty()
    ));
    let five = constant.result.scalar().unwrap().id;
    let OperationKind::CallStructuralScalar {
        callee,
        arguments,
        structural_arguments,
        ..
    } = &called.kind
    else {
        panic!("a scalar-result call with a record argument");
    };
    assert_eq!(*callee, id::<MachineId>(2));
    assert_eq!(arguments, &[five]);
    assert_eq!(
        structural_arguments,
        &[StructuralArgument::whole(argument, StructuralAccess::Owned)]
    );
    // The invocation row keeps the authored order across both lanes.
    let invocation = tables.invocations.get(id(1)).unwrap();
    assert_eq!(
        invocation.actuals,
        [
            Actual::Place(*tables.roots.get(argument).unwrap()),
            Actual::Value(five)
        ]
    );
    // The consumed home is retired on the edge into the continuation, which
    // returns the call's result.
    let Terminator::Jump {
        target,
        cleanup_actions,
        ..
    } = &entry.terminator
    else {
        panic!("continuation edge");
    };
    assert_eq!(
        cleanup_actions,
        &[terminal_psi::TerminalAffineCleanupAction::RetireHome(
            argument
        )]
    );
    let result = called.result.scalar().unwrap().id;
    assert!(matches!(
        block(&machine, target.get()).terminator,
        Terminator::Return { value, .. } if value == result
    ));
}

#[test]
fn a_projected_record_is_copied_out_by_its_path() {
    // ends(l: Line) -> Point { l.to }
    let body = Body {
        assembly_target_requirement: Default::default(),
        slots: vec![line()],
        statements: vec![returns(member(place(0, line()), 1, point()))],
    };
    let (machine, tables) = lower_places(body, vec![shaped(vec![line()], Some(point()))]);
    let [copied] = block(&machine, 1).operations.as_slice() else {
        panic!("one copy");
    };
    let formal = machine.structural_parameters[0].place;
    let OperationKind::StructuralLeafCopy { source, path } = &copied.kind else {
        panic!("copy");
    };
    assert_eq!((*source, path.len()), (formal, 1));
    // The copy logs one row on its fresh root; its operation names the
    // source place by root and path. Naming `l.to` mints the entry content
    // of each leaf beneath it.
    let copy = produced(copied);
    assert_eq!(
        written(&tables, *tables.roots.get(copy).unwrap()),
        [(
            Content::Overwritten,
            ProgramPoint::AfterOperation(copied.id)
        )]
    );
    for field in [1, 2] {
        let from = projected(&tables, formal, &[4, field]);
        let values = tables.values.iter().filter(|(_, row)| {
            row.origin
                == ValueOrigin::StorageContent {
                    place: from,
                    after: None,
                }
        });
        assert_eq!(values.count(), 1);
    }
}

#[test]
fn a_module_with_records_declares_them_and_encodes() {
    // make(a: u32) -> Line { Line { to: Point { x: a, y: 7 }, from: ... } }
    let inner = |x: Expression| literal(vec![(0, x), (1, integer(7))], point());
    let mut bodies: IdTable<MachineId, Body> = IdTable::default();
    bodies.push(Body {
        assembly_target_requirement: Default::default(),
        slots: vec![u32_type().into()],
        statements: vec![returns(literal(
            vec![(1, inner(slot(0, u32_type()))), (0, inner(integer(1)))],
            line(),
        ))],
    });
    let mut signatures: IdTable<MachineId, Signature> = IdTable::default();
    signatures.push(shaped(vec![u32_type().into()], Some(line())));
    let elaboration = crate::lower_bodies(id(1), &bodies, &signatures, &records()).unwrap();
    let module = &elaboration.module;
    assert_eq!(module.types.structural_types.len(), 2);
    assert_eq!(module.layouts.native_layouts.records().count(), 2);
    assert!(
        module
            .types
            .structural_types
            .iter()
            .all(|declaration| declaration.is_copyable())
    );
    terminal_codec::encode_module(module).unwrap();
    // A scalar module declares nothing.
    let mut scalar_bodies: IdTable<MachineId, Body> = IdTable::default();
    scalar_bodies.push(Body {
        assembly_target_requirement: Default::default(),
        slots: Vec::new(),
        statements: vec![returns(integer(1))],
    });
    let mut scalar_signatures: IdTable<MachineId, Signature> = IdTable::default();
    scalar_signatures.push(signature(Vec::new(), Some(u32_type())));
    let scalar = crate::lower_bodies(
        id(1),
        &scalar_bodies,
        &scalar_signatures,
        &IdTable::default(),
    )
    .unwrap();
    assert!(scalar.module.types.structural_types.is_empty());
    assert_eq!(scalar.module.layouts.native_layouts.records().count(), 0);
}

fn store(slot: usize, path: &[usize], value: Expression) -> Statement {
    let mut destination = Expression {
        call_context: None,
        kind: ExpressionKind::Slot(slot),
        result: None,
        source: nowhere(),
    };
    for field in path {
        destination = Expression {
            call_context: None,
            kind: ExpressionKind::Field {
                base: Box::new(destination),
                field: *field,
            },
            result: None,
            source: nowhere(),
        };
    }
    Statement::Store {
        slot_home: None,
        destination,
        value,
        source: nowhere(),
    }
}

fn declare(slot: usize, home: Option<&str>) -> Statement {
    Statement::Declare {
        slot,
        home: home.map(str::to_owned),
        source: nowhere(),
    }
}

#[test]
fn a_moved_owned_field_is_refilled_before_its_whole_owner_is_transferred() {
    let mut records = records();
    for raw in 1..=2 {
        records.get_mut(id(raw)).unwrap().multiplicity =
            terminal_psi::StructuralMultiplicity::Affine;
    }
    let mut bodies = IdTable::default();
    bodies.push(Body {
        assembly_target_requirement: Default::default(),
        slots: vec![line(), point()],
        statements: vec![
            bind(1, member(place(0, line()), 0, point())),
            store(
                0,
                &[0],
                literal(vec![(0, integer(7)), (1, integer(9))], point()),
            ),
            store(
                0,
                &[0],
                literal(vec![(0, integer(11)), (1, integer(13))], point()),
            ),
            returns(place(0, line())),
        ],
    });
    let mut signatures = IdTable::default();
    signatures.push(shaped(vec![line()], Some(line())));
    let elaboration = crate::lower_bodies(id(1), &bodies, &signatures, &records)
        .expect("the exact moved field can be filled before whole-owner use");
    let machine = &elaboration.module.machines[0];
    assert!(machine.operations().any(|operation| matches!(
        &operation.kind,
        OperationKind::StoreStructuralField {
            disposition: terminal_psi::StructuralStoreDisposition::Vacant,
            path,
            ..
        } if !path.is_empty()
    )));
    let verified = terminal_semantics::plain_affine::verify(
        machine,
        &elaboration.module.types.structural_types,
    )
    .expect("the checker reconstructs the restored field's custody");
    assert!(verified.unavailable.is_empty());
    for actual in [
        terminal_psi::StructuralStoreDisposition::Vacant,
        terminal_psi::StructuralStoreDisposition::ReplaceDiscardable,
    ] {
        let mut forged = machine.clone();
        let operation = forged
            .blocks
            .iter_mut()
            .flat_map(|block| &mut block.operations)
            .find(|operation| {
                matches!(
                    &operation.kind,
                    OperationKind::StoreStructuralField { disposition, path, .. }
                        if !path.is_empty() && *disposition == actual
                )
            })
            .expect("the field is first vacant, then occupied");
        let OperationKind::StoreStructuralField { disposition, .. } = &mut operation.kind else {
            unreachable!()
        };
        *disposition = match actual {
            terminal_psi::StructuralStoreDisposition::Vacant => {
                terminal_psi::StructuralStoreDisposition::ReplaceDiscardable
            }
            terminal_psi::StructuralStoreDisposition::ReplaceDiscardable => {
                terminal_psi::StructuralStoreDisposition::Vacant
            }
        };
        assert!(
            matches!(
                terminal_semantics::plain_affine::verify(
                    &forged,
                    &elaboration.module.types.structural_types,
                ),
                Err(terminal_semantics::plain_affine::Error::Malformed { .. })
            ),
            "the supplied disposition cannot substitute for actual vacancy"
        );
    }
}

#[test]
fn a_subrecord_with_all_owned_fields_moved_out_can_be_filled_whole() {
    let mut records = records();
    for raw in 1..=2 {
        records.get_mut(id(raw)).unwrap().multiplicity =
            terminal_psi::StructuralMultiplicity::Affine;
    }
    records.push(RecordType {
        multiplicity: terminal_psi::StructuralMultiplicity::Affine,
        cleanup: None,
        identity: "Envelope".into(),
        shape: crate::StorageShape::Record(vec![
            RecordField {
                id: id(5),
                identity: "line".into(),
                value_type: line(),
                byte_predicates: semantic_vocabulary::ByteSequencePredicateSet::EMPTY,
            },
            RecordField {
                id: id(6),
                identity: "untouched".into(),
                value_type: point(),
                byte_predicates: semantic_vocabulary::ByteSequencePredicateSet::EMPTY,
            },
        ]),
        requires: Vec::new(),
        authored_layout: None,
        has_erased_lifetimes: false,
        erased: Vec::new(),
    });
    let envelope = ValueType::record(id(3));
    let endpoint = |field| member(member(place(0, envelope), 0, line()), field, point());
    let point_value = |x, y| literal(vec![(0, integer(x)), (1, integer(y))], point());
    let mut bodies = IdTable::default();
    bodies.push(Body {
        assembly_target_requirement: Default::default(),
        slots: vec![envelope, point(), point()],
        statements: vec![
            bind(1, endpoint(0)),
            bind(2, endpoint(1)),
            store(
                0,
                &[0],
                literal(
                    vec![(0, point_value(7, 9)), (1, point_value(11, 13))],
                    line(),
                ),
            ),
            returns(place(0, envelope)),
        ],
    });
    let mut signatures = IdTable::default();
    signatures.push(shaped(vec![envelope], Some(envelope)));
    let elaboration = crate::lower_bodies(id(1), &bodies, &signatures, &records)
        .expect("all moved children leave their exact containing subrecord vacant");
    let machine = &elaboration.module.machines[0];
    assert!(machine.operations().any(|operation| matches!(
        &operation.kind,
        OperationKind::StoreStructuralField {
            disposition: terminal_psi::StructuralStoreDisposition::Vacant, path, ..
        } if path.len() == 1
    )));
    let checked = terminal_semantics::plain_affine::verify(
        machine,
        &elaboration.module.types.structural_types,
    )
    .expect("the containing owner is reconstructed from the complete subtree");
    assert!(checked.unavailable.is_empty());
}

#[test]
fn a_field_store_is_one_operation_and_one_row_on_its_exact_leaf() {
    // f() -> u32 {
    //     let p = Point { x: 1, y: 2 };
    //     mutable l = Line { from: p, to: p };
    //     l.from.x = 5;
    //     l.to = p;
    //     l.from.x
    // }
    let body = Body {
        assembly_target_requirement: Default::default(),
        slots: vec![point(), line()],
        statements: vec![
            bind(0, literal(vec![(0, integer(1)), (1, integer(2))], point())),
            bind(
                1,
                literal(vec![(0, place(0, point())), (1, place(0, point()))], line()),
            ),
            store(1, &[0, 0], integer(5)),
            store(1, &[1], place(0, point())),
            returns(member(
                member(place(1, line()), 0, point()),
                0,
                u32_type().into(),
            )),
        ],
    };
    let (machine, tables) = lower_places(body, vec![shaped(Vec::new(), Some(u32_type().into()))]);
    let operations = &block(&machine, 1).operations;
    let kinds: Vec<_> = operations
        .iter()
        .map(|operation| match &operation.kind {
            OperationKind::IntegerConstant { .. } => "constant",
            OperationKind::EstablishRecord { .. } => "establish",
            OperationKind::StructuralLeafCopy { .. } => "copy",
            OperationKind::StructuralScalarFieldStore { .. } => "store",
            OperationKind::StoreStructuralField { .. } => "replace",
            OperationKind::PrimitiveScalarRead { .. } => "read",
            other => panic!("unexpected operation {other:?}"),
        })
        .collect();
    // The stored value is evaluated before its store, and the record value
    // is constructed (here copied whole) before it replaces the field.
    assert_eq!(
        kinds,
        [
            "constant",
            "constant",
            "establish",
            "copy",
            "copy",
            "establish",
            "constant",
            "store",
            "copy",
            "replace",
            "read"
        ]
    );
    let l = produced(&operations[5]);
    let five = operations[6].result.scalar().unwrap().id;
    let after = |position: usize| ProgramPoint::AfterOperation(operations[position].id);
    // `l.from.x = 5`: the path is the carrier `from`, the field the leaf
    // `x`, and a plain field carries no range obligation.
    assert!(matches!(
        &operations[7].kind,
        OperationKind::StructuralScalarFieldStore {
            destination,
            path,
            field,
            value,
            range_obligation: None,
        } if *destination == l && path.len() == 1 && *field == id(1) && *value == five
    ));
    assert!(matches!(
        operations[7].result,
        terminal_psi::OperationResult::Unit
    ));
    // One row, on exactly `l.from.x`. Its sibling `l.from.y` is not even a
    // place yet, and `l.from` keeps the one row its construction wrote.
    assert_eq!(
        written(&tables, projected(&tables, l, &[3, 1])),
        [(Content::Value(five), after(7))]
    );
    let from = projected(&tables, l, &[3]);
    assert_eq!(tables.places.get(from).unwrap().children.len(), 1);
    assert_eq!(written(&tables, from), [(Content::Overwritten, after(5))]);
    // `l.to = p`: the ordinary structural replacement of the field by an
    // already constructed root, not member stores. Its row says only that
    // `l.to` has new contents; the operation names where they came from.
    let copied = produced(&operations[8]);
    assert!(matches!(
        &operations[9].kind,
        OperationKind::StoreStructuralField {
            disposition: terminal_psi::StructuralStoreDisposition::ReplaceDiscardable,
            destination,
            path,
            field: None,
            value,
            ..
        } if *destination == l
            // The stored field is the one step of the path, by identity.
            && path.len() == 1
            && value.place == copied && value.path.is_empty()
    ));
    let to = projected(&tables, l, &[4]);
    assert_eq!(
        written(&tables, to),
        [
            (Content::Overwritten, after(5)),
            (Content::Overwritten, after(9))
        ]
    );
    assert!(tables.places.get(to).unwrap().children.is_empty());
    // No store mints an obligation.
    assert!(tables.obligations.is_empty());
}

#[test]
fn a_whole_assignment_constructs_its_value_then_replaces_the_same_root() {
    // f(a: u32) -> u32 { mutable p = Point { x: 1, y: 2 }; p = Point { x: p.y, y: a }; p.x }
    // A live loan of `p` must see the replacement, so the assignment stores
    // into the root `p` already names (structural_access.md: "Root, field,
    // and indexed destinations do not change construction semantics").
    let body = Body {
        assembly_target_requirement: Default::default(),
        slots: vec![u32_type().into(), point()],
        statements: vec![
            bind(1, literal(vec![(0, integer(1)), (1, integer(2))], point())),
            store(
                1,
                &[],
                literal(
                    vec![
                        (0, member(place(1, point()), 1, u32_type().into())),
                        (1, slot(0, u32_type())),
                    ],
                    point(),
                ),
            ),
            returns(member(place(1, point()), 0, u32_type().into())),
        ],
    };
    let (machine, tables) = lower_places(
        body,
        vec![shaped(vec![u32_type().into()], Some(u32_type().into()))],
    );
    let operations = &block(&machine, 1).operations;
    let (first, value) = (produced(&operations[2]), produced(&operations[4]));
    assert_ne!(first, value);
    // The operand `p.y` reads the old contents, before the new value exists.
    assert!(matches!(
        &operations[3].kind,
        OperationKind::PrimitiveScalarRead { source, path }
            if *source == first && path.as_slice() == [terminal_psi::StructuralPathSegment::Field(terminal_psi::TerminalIdentityIndex(2))]
    ));
    // The constructed value replaces the whole of the existing root.
    assert!(matches!(
        &operations[5].kind,
        OperationKind::StoreStructuralField { destination, path, field: None, value: stored, .. }
            if *destination == first && path.is_empty() && stored.place == value
    ));
    assert_eq!(
        written(&tables, *tables.roots.get(first).unwrap()).last(),
        Some(&(
            Content::Overwritten,
            ProgramPoint::AfterOperation(operations[5].id)
        ))
    );
    // From the assignment on, the local still names that root.
    assert!(matches!(
        &operations[6].kind,
        OperationKind::PrimitiveScalarRead { source, path }
            if *source == first && path.as_slice() == [terminal_psi::StructuralPathSegment::Field(terminal_psi::TerminalIdentityIndex(1))]
    ));
}

#[test]
fn a_local_without_an_initializer_logs_the_zero_it_is_established_with() {
    // f() -> u32 {
    //     mutable x: u32;  mutable p: Point;
    //     x = 3;  p.x = x;
    //     x
    // }
    let body = || Body {
        assembly_target_requirement: Default::default(),
        slots: vec![u32_type().into(), point()],
        statements: vec![
            declare(0, Some("named(name(u32))")),
            declare(1, None),
            store(0, &[], integer(3)),
            store(1, &[0], slot(0, u32_type())),
            returns(slot(0, u32_type())),
        ],
    };
    let mut bodies: IdTable<MachineId, Body> = IdTable::default();
    bodies.push(body());
    let mut signatures: IdTable<MachineId, Signature> = IdTable::default();
    signatures.push(shaped(Vec::new(), Some(u32_type().into())));
    let elaboration = crate::lower_bodies(id(1), &bodies, &signatures, &records()).unwrap();
    let machine = &elaboration.module.machines[0];
    let tables = elaboration.tables.machines.get(id(1)).unwrap();
    // The write log is lowering scratch, so read it from the same machine
    // lowered on its own.
    let (_, log) = lower_places(body(), vec![shaped(Vec::new(), Some(u32_type().into()))]);
    let operations = &block(machine, 1).operations;
    let kinds: Vec<_> = operations
        .iter()
        .map(|operation| match &operation.kind {
            OperationKind::IntegerConstant { .. } => "constant",
            OperationKind::EstablishPrimitiveLocal { .. } => "home",
            OperationKind::EstablishZeroedStructural {} => "zeroed",
            OperationKind::WriteOnlyPrimitiveStore { .. } => "write",
            OperationKind::PrimitiveScalarRead { .. } => "read",
            OperationKind::StructuralScalarFieldStore { .. } => "store",
            other => panic!("unexpected operation {other:?}"),
        })
        .collect();
    assert_eq!(
        kinds,
        [
            "constant", "home", "zeroed", "constant", "write", "read", "store", "read"
        ]
    );
    let (x, p) = (produced(&operations[1]), produced(&operations[2]));
    // The scalar home has the primitive structural type declared after the
    // two records, and the module with it still encodes.
    let home = operations[1]
        .result
        .as_structural()
        .unwrap()
        .structural_type;
    assert_eq!(home, id(3));
    assert!(matches!(
        elaboration.module.types.structural_types[2].shape,
        terminal_psi::StructuralTypeShape::PrimitiveScalar(scalar_type)
            if scalar_type == u32_type()
    ));
    terminal_codec::encode_module(&elaboration.module).unwrap();
    // The scalar declaration is zero-constructed: its home holds the zero
    // constant emitted just before the establishment, then what the store
    // wrote. `u32` admits zero, so the zero is an established value.
    let x_zero = operations[0].result.scalar().unwrap().id;
    let three = operations[3].result.scalar().unwrap().id;
    let x_root = *tables.roots.get(x).unwrap();
    assert_eq!(
        written(&log, x_root),
        [
            (
                Content::Value(x_zero),
                ProgramPoint::AfterOperation(operations[1].id)
            ),
            (
                Content::Value(three),
                ProgramPoint::AfterOperation(operations[4].id)
            )
        ]
    );
    // The data declaration names its whole zero establishment once. Only
    // later operations that actually select a leaf intern that projection.
    let zeroed = ProgramPoint::AfterOperation(operations[2].id);
    assert_eq!(
        written(&log, *tables.roots.get(p).unwrap()),
        [(Content::Overwritten, zeroed)]
    );
    let p_root = *tables.roots.get(p).unwrap();
    assert!(
        tables
            .places
            .get(p_root)
            .unwrap()
            .child(&tables.places, Segment::Field(id(2)))
            .is_none()
    );
    // Each use of `x` is a fresh read of its home, and the store into `p.x`
    // records that read's value independently of the whole zero establishment.
    let read = operations[5].result.scalar().unwrap().id;
    assert!(matches!(
        &operations[5].kind,
        OperationKind::PrimitiveScalarRead { source, path } if *source == x && path.is_empty()
    ));
    assert_eq!(
        written(&log, projected(tables, p, &[1])),
        [(
            Content::Value(read),
            ProgramPoint::AfterOperation(operations[6].id)
        )]
    );
    // Two rows on the scalar home, one on the record and one on its written leaf.
    assert_eq!(log.writes.len(), 4);
    // `Point` has no `requires`, so its zero establishment owes nothing.
    assert!(tables.obligations.is_empty());
    // A scalar home with no type identity cannot be declared.
    let mut nameless: IdTable<MachineId, Body> = IdTable::default();
    nameless.push(Body {
        assembly_target_requirement: Default::default(),
        statements: vec![declare(0, None), returns(integer(1))],
        ..body()
    });
    let refusal = crate::lower_bodies(id(1), &nameless, &signatures, &records()).unwrap_err();
    assert_eq!(
        refusal.reason,
        terminal_check_tables::RefusalReason::ForeignIdentity
    );
    assert_eq!(refusal.detail, "scalar home without a type identity");
}

// Sums by structure. `Shape` is type 2 beside `Point`: `Dot(at: u32)` is case
// 1 with field 3, `Pair(l: u32, r: u32)` case 2 with fields 4 and 5,
// `Boxed(inner: Point)` case 3 with field 6, and `Empty` case 4.

use semantic_vocabulary::StructuralCaseId;
use terminal_check_tables::RefusalReason;
use terminal_psi::{StructuralPathSegment, StructuralTypeShape};

use crate::body::CaseType;

const DOT: usize = 0;
const PAIR: usize = 1;
const BOXED: usize = 2;
const EMPTY: usize = 3;

fn shape() -> ValueType {
    ValueType::record(id(2))
}

fn sums() -> IdTable<StructuralTypeId, RecordType> {
    let field = |raw, spelled: &str, value_type| RecordField {
        id: id(raw),
        identity: spelled.to_owned(),
        value_type,
        byte_predicates: semantic_vocabulary::ByteSequencePredicateSet::EMPTY,
    };
    let case = |raw, spelled: &str, fields| CaseType {
        id: id(raw),
        identity: spelled.to_owned(),
        fields,
    };
    let scalar = ValueType::Scalar(u32_type(), Qualification::NONE);
    let mut records = IdTable::default();
    records.push(RecordType {
        multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
        cleanup: None,
        identity: String::from("Point"),
        shape: crate::StorageShape::Record(vec![field(1, "x", scalar), field(2, "y", scalar)]),
        requires: Vec::new(),
        authored_layout: None,
        has_erased_lifetimes: false,
        erased: Vec::new(),
    });
    records.push(RecordType {
        multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
        cleanup: None,
        identity: String::from("Shape"),
        shape: crate::StorageShape::Sum(vec![
            case(1, "Dot", vec![field(3, "at", scalar)]),
            case(
                2,
                "Pair",
                vec![field(4, "l", scalar), field(5, "r", scalar)],
            ),
            case(3, "Boxed", vec![field(6, "inner", point())]),
            case(4, "Empty", Vec::new()),
        ]),
        requires: Vec::new(),
        authored_layout: None,
        has_erased_lifetimes: false,
        erased: Vec::new(),
    });
    records
}

fn case_of(case: usize, fields: Vec<(usize, Expression)>) -> Expression {
    of_type(
        ExpressionKind::Case {
            mutable_omission: None,
            case,
            fields,
            erased: Vec::new(),
        },
        shape(),
    )
}

fn payload(base: Expression, case: usize, field: usize, result: ValueType) -> Expression {
    of_type(
        ExpressionKind::Payload {
            base: Box::new(base),
            case,
            field,
        },
        result,
    )
}

fn is_case(subject: Expression, case: usize) -> Expression {
    of_type(
        ExpressionKind::IsCase {
            subject: Box::new(subject),
            case,
        },
        ScalarType::Boolean.into(),
    )
}

fn try_lower_sums(
    body: Body,
    signatures: Vec<Signature>,
) -> terminal_check_tables::Checked<crate::lower::Lowered> {
    let mut signature_table: IdTable<MachineId, Signature> = IdTable::default();
    let mut outcome_table: IdTable<MachineId, Outcome> = IdTable::default();
    for signature in signatures {
        signature_table.push(signature);
        outcome_table.push(returns_normally());
    }
    lower_records(body, &signature_table, &outcome_table, &sums())
}

fn lower_sums(body: Body, signatures: Vec<Signature>) -> (TerminalMachine, LoweredTables) {
    with_writes(try_lower_sums(body, signatures).unwrap())
}

/// The place reached from root `root` by `segments`, which must be interned.
fn projected_by(tables: &MachineTables, root: PlaceId, segments: &[Segment]) -> ExactPlaceId {
    let mut place = *tables.roots.get(root).unwrap();
    for segment in segments {
        place = tables
            .places
            .get(place)
            .unwrap()
            .child(&tables.places, *segment)
            .unwrap();
    }
    place
}

fn case_segment(raw: u64) -> Segment {
    Segment::Case(id::<StructuralCaseId>(raw))
}

fn field_segment(raw: u64) -> Segment {
    Segment::Field(id::<StructuralFieldId>(raw))
}

#[test]
fn a_case_literal_evaluates_its_operands_in_authored_order_then_establishes_once() {
    // make() -> Shape { Shape::Pair { r: g(), l: 3 } }: `r`'s operand is
    // authored first, so the call runs before the constant, and the one
    // establishment follows both with its roster in declaration order.
    let body = Body {
        assembly_target_requirement: Default::default(),
        slots: Vec::new(),
        statements: vec![returns(case_of(
            PAIR,
            vec![(1, call(2, Vec::new(), Some(u32_type()))), (0, integer(3))],
        ))],
    };
    let (machine, tables) = lower_sums(
        body,
        vec![
            shaped(Vec::new(), Some(shape())),
            signature(Vec::new(), Some(u32_type())),
        ],
    );
    let entry = block(&machine, 1);
    let [called, constant, established] = entry.operations.as_slice() else {
        panic!("three operations");
    };
    assert!(matches!(called.kind, OperationKind::Call { .. }));
    let r = called.result.scalar().unwrap().id;
    let l = constant.result.scalar().unwrap().id;
    let OperationKind::EstablishStructuralCase {
        result_case,
        fields,
    } = &established.kind
    else {
        panic!("case establishment");
    };
    assert_eq!(*result_case, id(2));
    let roster: Vec<_> = fields
        .iter()
        .map(|field| match field.value {
            RecordFieldValue::Scalar {
                value,
                range_obligation: None,
            } => (field.field, value),
            _ => panic!("plain scalar initializer"),
        })
        .collect();
    assert_eq!(roster, [(id(4), l), (id(5), r)]);
    // The root is written whole, then each payload leaf with its operand,
    // all at the establishment. No row names the case: the operation does.
    let root = produced(established);
    let after = ProgramPoint::AfterOperation(established.id);
    assert_eq!(
        written(&tables, projected_by(&tables, root, &[])),
        [(Content::Overwritten, after)]
    );
    let leaf = |field| projected_by(&tables, root, &[case_segment(2), field_segment(field)]);
    assert_eq!(written(&tables, leaf(4)), [(Content::Value(l), after)]);
    assert_eq!(written(&tables, leaf(5)), [(Content::Value(r), after)]);
    assert_eq!(tables.writes.len(), 3);

    // A case without payload is `EstablishScalarCase` with no field, and
    // one row on its root.
    let (machine, tables) = lower_sums(
        Body {
            assembly_target_requirement: Default::default(),
            slots: Vec::new(),
            statements: vec![returns(case_of(EMPTY, Vec::new()))],
        },
        vec![shaped(Vec::new(), Some(shape()))],
    );
    let [established] = block(&machine, 1).operations.as_slice() else {
        panic!("one operation");
    };
    assert!(matches!(
        &established.kind,
        OperationKind::EstablishScalarCase { result_case, fields }
            if *result_case == id(4) && fields.is_empty()
    ));
    assert_eq!(tables.writes.len(), 1);
}

/// `weigh(s: Shape) -> u32 { transition s { arms } }` over the formal.
fn weigh(arms: Vec<(usize, Expression)>, default: Option<Expression>) -> Body {
    let arm = |value: Expression| (Target::Value(value), nowhere());
    Body {
        assembly_target_requirement: Default::default(),
        slots: vec![shape()],
        statements: vec![Statement::Dispatch {
            subject: place(0, shape()),
            arms: arms
                .into_iter()
                .map(|(case, value)| (CaseSelector::tag(case), Target::Value(value), nowhere()))
                .collect(),
            default: default.map(arm),
            source: nowhere(),
        }],
    }
}

fn weighs() -> Vec<Signature> {
    vec![shaped(vec![shape()], Some(u32_type().into()))]
}

#[test]
fn a_dispatch_lists_every_declared_case_and_binds_scalar_payloads_as_block_parameters() {
    // transition s { Pair { l, r } -> r   Dot { at } -> at   _ -> 0 }
    let scalar = ValueType::Scalar(u32_type(), Qualification::NONE);
    let subject = || place(0, shape());
    let (machine, tables) = lower_sums(
        weigh(
            vec![
                (PAIR, payload(subject(), PAIR, 1, scalar)),
                (DOT, payload(subject(), DOT, 0, scalar)),
            ],
            Some(integer(0)),
        ),
        weighs(),
    );
    let entry = block(&machine, 1);
    assert!(entry.operations.is_empty(), "the subject is not copied");
    let Terminator::StructuralCase {
        source,
        path,
        cases,
    } = &entry.terminator
    else {
        panic!("dispatch");
    };
    assert_eq!(*source, id::<PlaceId>(1));
    assert!(path.is_empty());
    // One edge per declared case, in declaration order, whatever order the
    // arms were authored in; the cases no arm names share the wildcard's
    // block.
    let roster: Vec<_> = cases
        .iter()
        .map(|edge| (edge.case, edge.target, edge.payload_fields.clone()))
        .collect();
    let (pair, dot, rest) = (id::<BlockId>(2), id::<BlockId>(3), id::<BlockId>(4));
    assert_eq!(
        roster,
        [
            (id(1), dot, vec![id(3)]),
            (id(2), pair, vec![id(4), id(5)]),
            (id(3), rest, Vec::new()),
            (id(4), rest, Vec::new()),
        ]
    );
    // Each scalar payload field is one parameter of its arm's block, and
    // the arm's value is that parameter: no read is emitted.
    for (arm, bound, returned) in [(pair, 2, 1), (dot, 1, 0)] {
        let arm = block(&machine, arm.get());
        assert_eq!(arm.parameters.len(), bound);
        assert!(arm.operations.is_empty());
        let parameter = arm.parameters[returned].id;
        assert_eq!(
            tables.values.get(parameter).unwrap().origin,
            ValueOrigin::BlockParameter {
                block: arm.id,
                position: returned as u32,
            }
        );
        assert!(matches!(
            arm.terminator,
            Terminator::Return { value, .. } if value == parameter
        ));
    }
    assert!(block(&machine, rest.get()).parameters.is_empty());

    // A declared case with no arm and no wildcard is a compile error of
    // the program, reported where the roster is built.
    let missing = try_lower_sums(
        weigh(
            vec![(PAIR, integer(1)), (DOT, integer(2)), (BOXED, integer(3))],
            None,
        ),
        weighs(),
    )
    .unwrap_err();
    assert_eq!(missing.reason, RefusalReason::Violation);
    assert_eq!(missing.detail, "this dispatch does not cover case `Empty`");
    // A wildcard after arms naming every declared case is an unreachable
    // branch: accepted, left out of the lowered form, and recorded for its
    // advisory warning (state_contracts.md, "Unreachable branches").
    let dead = try_lower_sums(
        weigh(
            vec![
                (PAIR, integer(1)),
                (DOT, integer(2)),
                (BOXED, integer(3)),
                (EMPTY, integer(4)),
            ],
            Some(integer(5)),
        ),
        weighs(),
    )
    .unwrap();
    assert_module_and_tables_agree(&dead.machine, &dead.tables);
    assert_eq!(dead.sources.dead_wildcards.len(), 1);
    let entered: Vec<BlockId> = dead
        .machine
        .blocks
        .iter()
        .flat_map(|block| match &block.terminator {
            Terminator::StructuralCase { cases, .. } => {
                cases.iter().map(|case| case.target).collect::<Vec<_>>()
            }
            _ => Vec::new(),
        })
        .collect();
    // Four declared cases, each entering its own named arm; the wildcard's
    // value `5` is lowered nowhere.
    assert_eq!(entered.len(), 4);
    entered.iter().enumerate().for_each(|(at, block)| {
        assert!(!entered[..at].contains(block));
    });
    assert_eq!(dead.machine.blocks.len(), 5);
}

#[test]
fn a_value_match_left_with_no_arm_refuses_its_uncovered_cases() {
    // f(s: Shape) -> u32 { match s {} }: a specialization can prune every
    // arm. The tag dispatch still names each case that has no arm.
    let scalar = ValueType::Scalar(u32_type(), Qualification::NONE);
    let matched = of_type(
        ExpressionKind::Match {
            subjects: vec![crate::body::MatchOperand {
                capture: arena::Handle::from_arena_index(1),
                value: place(0, shape()),
            }],
            arms: Vec::new(),
            default: None,
        },
        scalar,
    );
    let refused = try_lower_sums(
        Body {
            assembly_target_requirement: Default::default(),
            slots: vec![shape()],
            statements: vec![returns(matched)],
        },
        weighs(),
    )
    .unwrap_err();
    assert_eq!(refused.reason, RefusalReason::Violation);
    assert_eq!(refused.detail, "this dispatch does not cover case `Dot`");
}

#[test]
fn a_value_match_joins_its_arms_with_the_result_as_one_block_parameter() {
    // f(s: Shape) -> u32 { (match s { Dot { at } -> at, _ -> 7 }) & 1 }
    let scalar = ValueType::Scalar(u32_type(), Qualification::NONE);
    let matched = of_type(
        ExpressionKind::Match {
            subjects: vec![crate::body::MatchOperand {
                capture: arena::Handle::from_arena_index(1),
                value: place(0, shape()),
            }],
            arms: vec![(
                Selector::Case(CaseSelector::tag(DOT)),
                payload(place(0, shape()), DOT, 0, scalar),
            )],
            default: Some(Box::new(integer(7))),
        },
        scalar,
    );
    let (machine, tables) = lower_sums(
        Body {
            assembly_target_requirement: Default::default(),
            slots: vec![shape()],
            statements: vec![returns(strict(
                Strict::BitwiseAnd,
                matched,
                integer(1),
                u32_type(),
            ))],
        },
        weighs(),
    );
    assert!(matches!(
        block(&machine, 1).terminator,
        Terminator::StructuralCase { .. }
    ));
    // Blocks: 2 the `Dot` arm, 3 the wildcard arm, 4 the join.
    let join = block(&machine, 4);
    let [result] = join.parameters.as_slice() else {
        panic!("one result parameter");
    };
    assert_eq!(
        tables.values.get(result.id).unwrap().origin,
        ValueOrigin::BlockParameter {
            block: join.id,
            position: 0,
        }
    );
    let arrival = |raw| match &block(&machine, raw).terminator {
        Terminator::Jump {
            target, arguments, ..
        } => {
            assert_eq!(*target, join.id);
            arguments.clone()
        }
        other => panic!("an arm jumps to the join, found {other:?}"),
    };
    // The `Dot` arm passes its payload parameter, the wildcard its constant.
    assert_eq!(arrival(2), [block(&machine, 2).parameters[0].id]);
    let seven = block(&machine, 3).operations[0].result.scalar().unwrap().id;
    assert_eq!(arrival(3), [seven]);
    // What follows the match runs in the join and uses its parameter.
    assert!(matches!(
        join.operations.last().unwrap().kind,
        OperationKind::IntegerBitwiseAnd { left, .. } if left == result.id
    ));
}

#[test]
fn a_case_test_observes_the_sum_in_place_and_a_payload_read_ends_its_carrier_in_the_case() {
    // f(s: Shape) -> u32 { transition s in Shape::Dot { true -> s.at } 9 }
    let scalar = ValueType::Scalar(u32_type(), Qualification::NONE);
    let (machine, tables) = lower_sums(
        Body {
            assembly_target_requirement: Default::default(),
            slots: vec![shape()],
            statements: vec![
                Statement::Arm {
                    guard: ArmGuard::When(is_case(place(0, shape()), DOT)),
                    target: Target::Value(payload(place(0, shape()), DOT, 0, scalar)),
                    source: nowhere(),
                },
                returns(integer(9)),
            ],
        },
        weighs(),
    );
    let input = tables.roots.get(id(1)).unwrap();
    let input = tables.places.get(*input).unwrap();
    assert!(input.child(&tables.places, case_segment(1)).is_some());
    assert!(input.child(&tables.places, case_segment(4)).is_none());
    let [test] = block(&machine, 1).operations.as_slice() else {
        panic!("one operation");
    };
    assert!(matches!(
        &test.kind,
        OperationKind::StructuralCaseMembership { source, path, case }
            if *source == id::<PlaceId>(1) && path.is_empty() && *case == id(1)
    ));
    // Outside a dispatch on that place the payload is read, and the read's
    // carrier is the one `Case` step.
    let [read] = block(&machine, 2).operations.as_slice() else {
        panic!("one read");
    };
    assert!(matches!(
        &read.kind,
        OperationKind::PrimitiveScalarRead { source, path }
            if *source == id::<PlaceId>(1)
                && path.as_slice() == [terminal_psi::StructuralPathSegment::Case(id(1)), terminal_psi::StructuralPathSegment::Field(terminal_psi::TerminalIdentityIndex(4))]
    ));
}

#[test]
fn a_data_payload_is_copied_out_by_its_case_and_field() {
    // f(s: Shape) -> Point { transition s { Boxed { inner } -> inner  _ -> .. } }
    let (machine, _) = lower_sums(
        Body {
            assembly_target_requirement: Default::default(),
            slots: vec![shape()],
            statements: vec![Statement::Dispatch {
                subject: place(0, shape()),
                arms: vec![(
                    CaseSelector::tag(BOXED),
                    Target::Value(payload(place(0, shape()), BOXED, 0, point())),
                    nowhere(),
                )],
                default: Some((
                    Target::Value(literal(vec![(0, integer(0)), (1, integer(0))], point())),
                    nowhere(),
                )),
                source: nowhere(),
            }],
        },
        vec![shaped(vec![shape()], Some(point()))],
    );
    // A data payload field is no block parameter; the arm copies it whole.
    let arm = block(&machine, 2);
    assert!(arm.parameters.is_empty());
    let [copy] = arm.operations.as_slice() else {
        panic!("one copy");
    };
    let OperationKind::StructuralLeafCopy { source, path } = &copy.kind else {
        panic!("whole copy");
    };
    // Root 1 is the formal, root 2 the machine's result place.
    assert_eq!(*source, id::<PlaceId>(1));
    assert!(matches!(
        path.as_slice(),
        [StructuralPathSegment::Case(case), StructuralPathSegment::Field(_)] if *case == id(3)
    ));
}

#[test]
fn sum_case_arms_lower_crashes_and_payload_field_reads() {
    let scalar = ValueType::Scalar(u32_type(), Qualification::NONE);
    // A crash inside a case arm lowers to `Terminator::Crash` with a
    // `CrashCoverage` obligation so stage 06 checks it against the machine's
    // `crashes?` contract under the selected case.
    let lowered = try_lower_sums(
        Body {
            assembly_target_requirement: Default::default(),
            slots: vec![shape()],
            statements: vec![Statement::Dispatch {
                subject: place(0, shape()),
                arms: vec![(
                    CaseSelector::tag(DOT),
                    Target::Crash(CrashCause::Trap),
                    nowhere(),
                )],
                default: Some((Target::Value(integer(0)), nowhere())),
                source: nowhere(),
            }],
        },
        weighs(),
    )
    .expect("crash in a case arm lowers with its CrashCoverage obligation");
    let crash_block = lowered
        .machine
        .blocks
        .iter()
        .find(|block| {
            matches!(
                block.terminator,
                Terminator::Crash {
                    cause: CrashCause::Trap,
                    ..
                }
            )
        })
        .expect("case arm emits a Crash terminator");
    assert!(
        lowered.tables.obligations.iter().any(|(_, row)| matches!(
            row.kind,
            ObligationKind::CrashCoverage {
                site: CrashSite::Block(site),
                cause: CrashCause::Trap,
            } if site == crash_block.id
        )),
        "case arm crash must mint a CrashCoverage obligation"
    );
    // A field read through a data payload is lowered: the `Case` step is a
    // segment of the read's path, and the checker's payload judgment decides
    // whether that case is established where the read stands.
    let inner = payload(place(0, shape()), BOXED, 0, point());
    try_lower_sums(
        Body {
            assembly_target_requirement: Default::default(),
            slots: vec![shape()],
            statements: vec![returns(member(inner, 0, scalar))],
        },
        weighs(),
    )
    .unwrap();
}

#[test]
fn a_module_with_a_sum_declares_its_cases_and_encodes() {
    let mut bodies: IdTable<MachineId, Body> = IdTable::default();
    bodies.push(Body {
        assembly_target_requirement: Default::default(),
        slots: vec![u32_type().into()],
        statements: vec![returns(case_of(DOT, vec![(0, slot(0, u32_type()))]))],
    });
    let mut signatures: IdTable<MachineId, Signature> = IdTable::default();
    signatures.push(shaped(vec![u32_type().into()], Some(shape())));
    let elaboration = crate::lower_bodies(id(1), &bodies, &signatures, &sums()).unwrap();
    let module = &elaboration.module;
    let StructuralTypeShape::Sum { cases } = &module.types.structural_types[1].shape else {
        panic!("a sum");
    };
    let declared: Vec<_> = cases
        .iter()
        .map(|case| {
            (
                case.id,
                case.fields.iter().map(|field| field.id).collect::<Vec<_>>(),
            )
        })
        .collect();
    assert_eq!(
        declared,
        [
            (id(1), vec![id(3)]),
            (id(2), vec![id(4), id(5)]),
            (id(3), vec![id(6)]),
            (id(4), Vec::new()),
        ]
    );
    // The decoder wants a layout row per record and none per sum.
    assert_eq!(module.layouts.native_layouts.records().count(), 1);
    terminal_codec::encode_module(module).unwrap();
}

// Data `requires`: lowering mints one `DataDomain` obligation per clause an
// operation owes, before the operation.

/// `Point` with `requires x <= y`, `Line` with `requires from.x <= to.x`
/// and with a second clause `from.y <= to.y`, and `Shape` unconstrained.
fn constrained() -> IdTable<StructuralTypeId, RecordType> {
    let own = |fields: &[u64]| ScalarTerm::IntegerField {
        version: semantic_vocabulary::ContentPlaceVersion::Current,
        root: crate::self_place().unwrap(),
        path: fields
            .iter()
            .map(|field| CanonicalStructuralPathSegment::Field(id(*field)))
            .collect(),
        scalar_type: match u32_type() {
            ScalarType::Integer(integer) => integer,
            other => panic!("u32 is an integer, found {other:?}"),
        },
    };
    let mut records = records();
    records.get_mut(id(1)).unwrap().requires = vec![Proposition::LessOrEqual(own(&[1]), own(&[2]))];
    records.get_mut(id(2)).unwrap().requires = vec![
        Proposition::LessOrEqual(own(&[3, 1]), own(&[4, 1])),
        Proposition::LessOrEqual(own(&[3, 2]), own(&[4, 2])),
    ];
    records
}

#[test]
fn each_operation_that_forms_or_changes_a_constrained_value_owes_its_clauses() {
    // f() -> u32 {
    //     mutable l: Line;                       // zero: Line 2, from 1, to 1
    //     let p: Point = Point { x: 1, y: 2 };   // Point 1
    //     l.to = p;                              // Line 2
    //     l.from.x = 1;                          // Point 1, then Line 2
    //     1
    // }
    let body = Body {
        assembly_target_requirement: Default::default(),
        slots: vec![line(), point()],
        statements: vec![
            declare(0, None),
            bind(1, literal(vec![(0, integer(1)), (1, integer(2))], point())),
            store(0, &[1], place(1, point())),
            store(0, &[0, 0], integer(1)),
            returns(integer(1)),
        ],
    };
    let mut bodies: IdTable<MachineId, Body> = IdTable::default();
    bodies.push(body);
    let mut signatures: IdTable<MachineId, Signature> = IdTable::default();
    signatures.push(shaped(Vec::new(), Some(u32_type().into())));
    let elaboration = crate::lower_bodies(id(1), &bodies, &signatures, &constrained()).unwrap();
    // Each type's declaration in the module states its clauses; the checker
    // reads them from there.
    let declared = &elaboration.module.types.structural_types;
    assert_eq!(
        declared[0].requires,
        constrained().get(id(1)).unwrap().requires
    );
    assert_eq!(
        declared[1].requires,
        constrained().get(id(2)).unwrap().requires
    );
    let machine = &elaboration.module.machines[0];
    let tables = elaboration.tables.machines.get(id(1)).unwrap();
    let entry_block = block(machine, 1);
    let operations = &entry_block.operations;
    let owing = |select: fn(&OperationKind) -> bool| {
        let operation = operations
            .iter()
            .find(|operation| select(&operation.kind))
            .unwrap()
            .id;
        let before = operations
            .iter()
            .position(|candidate| candidate.id == operation)
            .unwrap();
        let clauses: Vec<u32> = tables
            .obligations
            .iter()
            .filter_map(|(_, row)| match row.kind {
                ObligationKind::DataDomain {
                    operation: owner,
                    clause,
                } if owner == operation => {
                    // Created at the point before the operation, never
                    // after it.
                    assert_eq!(
                        row.created_at,
                        before
                            .checked_sub(1)
                            .map_or(ProgramPoint::BlockEntry(entry_block.id), |previous| {
                                ProgramPoint::AfterOperation(operations[previous].id)
                            },)
                    );
                    Some(clause)
                }
                _ => None,
            })
            .collect();
        clauses
    };
    assert_eq!(
        owing(|kind| matches!(kind, OperationKind::EstablishZeroedStructural {})),
        [0, 1, 2, 3]
    );
    assert_eq!(
        owing(|kind| matches!(kind, OperationKind::EstablishRecord { .. })),
        [0]
    );
    assert_eq!(
        owing(|kind| matches!(kind, OperationKind::StoreStructuralField { .. })),
        [0, 1]
    );
    assert_eq!(
        owing(|kind| matches!(kind, OperationKind::StructuralScalarFieldStore { .. })),
        [0, 1, 2]
    );
    assert_eq!(tables.obligations.len(), 10);
    // The clauses are part of the encoded module: they survive a byte round
    // trip, so they are in the artifact's identity.
    let bytes = terminal_codec::encode_module(&elaboration.module).unwrap();
    let decoded = terminal_codec::decode_module(&bytes).unwrap();
    assert_eq!(
        decoded.types.structural_types,
        elaboration.module.types.structural_types
    );
}

#[test]
fn an_entry_clause_over_a_record_formals_field_encodes_in_the_module_contract() {
    // peek(p: Point) -> u32 requires p.x == 7 { p.y }
    // The clause is a field term rooted at the formal's place, the first
    // place of the machine, and the module that carries it encodes.
    let field = ScalarTerm::IntegerField {
        version: semantic_vocabulary::ContentPlaceVersion::Current,
        root: id(1),
        path: vec![CanonicalStructuralPathSegment::Field(id(1))],
        scalar_type: match u32_type() {
            ScalarType::Integer(integer) => integer,
            other => panic!("u32 is an integer, found {other:?}"),
        },
    };
    let seven = ScalarTerm::integer(
        match u32_type() {
            ScalarType::Integer(integer) => integer,
            other => panic!("u32 is an integer, found {other:?}"),
        },
        semantic_vocabulary::IntegerValue::Unsigned(7),
    )
    .unwrap();
    let clause = crate::canonical::equal(field, seven, id(1)).unwrap();
    let mut bodies: IdTable<MachineId, Body> = IdTable::default();
    bodies.push(Body {
        assembly_target_requirement: Default::default(),
        slots: vec![point()],
        statements: vec![returns(member(place(0, point()), 1, u32_type().into()))],
    });
    let mut signatures: IdTable<MachineId, Signature> = IdTable::default();
    signatures.push(Signature {
        requires: vec![clause.clone()],
        ..shaped(vec![point()], Some(u32_type().into()))
    });
    let elaboration = crate::lower_bodies(id(1), &bodies, &signatures, &records()).unwrap();
    let machine = &elaboration.module.machines[0];
    assert_eq!(machine.contract.requires, [clause]);
    assert_eq!(machine.structural_parameters[0].place, id::<PlaceId>(1));
    terminal_codec::encode_module(&elaboration.module).unwrap();
}

/// `main() -> u32 { let w [erased]: u32 = 100; keep(70, w) }` with
/// `keep(n: u32, bound [erased]: u32) -> u32 requires n < bound { n }`.
fn erased_module() -> crate::Elaboration {
    let mut bodies: IdTable<MachineId, Body> = IdTable::default();
    let mut signatures: IdTable<MachineId, Signature> = IdTable::default();
    bodies.push(Body {
        assembly_target_requirement: Default::default(),
        slots: scalars(vec![u32_type()]),
        statements: vec![
            Statement::Witness {
                slot: 0,
                term: integer(100),
            },
            returns(call(
                2,
                vec![integer(70), slot(0, u32_type())],
                Some(u32_type()),
            )),
        ],
    });
    signatures.push(signature(Vec::new(), Some(u32_type())));
    bodies.push(Body {
        assembly_target_requirement: Default::default(),
        slots: scalars(vec![u32_type(), u32_type()]),
        statements: vec![returns(slot(0, u32_type()))],
    });
    let bound = ScalarTerm::Value {
        id: id(3),
        scalar_type: u32_type(),
    };
    signatures.push(Signature {
        erased: vec![1],
        requires: vec![Proposition::LessThan(
            ScalarTerm::Value {
                id: id(1),
                scalar_type: u32_type(),
            },
            bound,
        )],
        ..signature(vec![u32_type(), u32_type()], Some(u32_type()))
    });
    crate::lower_bodies(id(1), &bodies, &signatures, &IdTable::default()).unwrap()
}

/// contracts.md, "Explicit erased bindings": "The binding remains in checking
/// and semantic identity but contributes no runtime field, address, read, or
/// cleanup." encoding.md: "Erased formals occupy no tag."
#[test]
fn an_erased_formal_has_an_identity_and_no_runtime_lane() {
    let elaboration = erased_module();
    let keep = &elaboration.module.machines[1];
    // One runtime parameter; the erased one is declared in the contract.
    assert_eq!(keep.parameters.len(), 1);
    assert_eq!(keep.parameter_order.len(), 1);
    let erased = &keep.contract.erased_scalar_formals;
    assert_eq!(erased.len(), 1);
    assert_eq!((erased[0].id, erased[0].scalar_type), (id(3), u32_type()));
    // Runtime formal, result pseudo-value, erased formal: three values, the
    // erased one an invocation formal at its authored position.
    let tables = elaboration.tables.machines.get(id(2)).unwrap();
    assert_eq!(tables.values.len(), 3);
    assert_eq!(
        tables.values.get(id(3)).unwrap().origin,
        ValueOrigin::MachineParameter { position: 1 }
    );
    assert_eq!(
        tables.values.get(id(2)).unwrap().origin,
        ValueOrigin::MachineResult
    );
    // The body returns `n` and emits nothing.
    assert!(keep.blocks.iter().all(|block| block.operations.is_empty()));
}

/// The argument at an erased position is a term of the call, not an operand:
/// no operation computes it, the erased local before it emits nothing, and
/// the invocation row lists only the runtime actual.
#[test]
fn an_erased_argument_is_a_term_and_evaluates_nothing() {
    let elaboration = erased_module();
    let main = &elaboration.module.machines[0];
    let operations: Vec<_> = main
        .blocks
        .iter()
        .flat_map(|block| &block.operations)
        .collect();
    assert_eq!(operations.len(), 2);
    assert!(matches!(
        operations[0].kind,
        OperationKind::IntegerConstant {
            value: IntegerValue::Unsigned(70)
        }
    ));
    let OperationKind::Call {
        arguments,
        erased_arguments,
        requirement_obligations,
        ..
    } = &operations[1].kind
    else {
        panic!("the second operation is the call")
    };
    assert_eq!(arguments.len(), 1);
    assert_eq!(requirement_obligations.len(), 1);
    assert_eq!(
        erased_arguments,
        &vec![ScalarTerm::Integer {
            scalar_type: IntegerType::new(IntegerSign::Unsigned, 32).unwrap(),
            value: IntegerValue::Unsigned(100),
        }]
    );
    let tables = elaboration.tables.machines.get(id(1)).unwrap();
    let row = tables.invocations.get(id(1)).unwrap();
    assert_eq!(row.actuals, vec![Actual::Value(arguments[0])]);
    // The module is one Terminal Psi's codec accepts and reads back.
    let bytes = terminal_codec::encode_module(&elaboration.module).unwrap();
    terminal_codec::decode_module(&bytes).unwrap();
}

/// A runtime expression cannot read an erased binding, and an erased term
/// cannot read storage or compute: lowering refuses a body that does.
#[test]
fn an_erased_binding_is_refused_as_a_runtime_value() {
    let body = Body {
        assembly_target_requirement: Default::default(),
        slots: scalars(vec![u32_type()]),
        statements: vec![returns(slot(0, u32_type()))],
    };
    let erased = Signature {
        erased: vec![0],
        ..signature(vec![u32_type()], Some(u32_type()))
    };
    let refusal = try_lower(body, vec![erased], vec![returns_normally()]).unwrap_err();
    assert_eq!(
        refusal.detail,
        "completion an erased binding is read as a runtime value"
    );
    let computed = Body {
        assembly_target_requirement: Default::default(),
        slots: scalars(vec![u32_type(), u32_type()]),
        statements: vec![Statement::Witness {
            slot: 1,
            term: strict(Strict::Add, slot(0, u32_type()), integer(1), u32_type()),
        }],
    };
    let refusal = try_lower(
        computed,
        vec![signature(vec![u32_type()], None)],
        vec![returns_normally()],
    )
    .unwrap_err();
    assert_eq!(
        refusal.detail,
        "expression erased term other than a literal or a binding"
    );
}
mod loops;

#[test]
fn a_scalar_match_evaluates_its_subject_once_and_tests_each_value_in_authored_order() {
    // Bind the match so each arm arrives at its value join.
    let matched = expression(
        ExpressionKind::Match {
            subjects: vec![crate::body::MatchOperand {
                capture: arena::Handle::from_arena_index(1),
                value: call(2, Vec::new(), Some(u32_type())),
            }],
            arms: vec![
                (Selector::Value(integer(0)), integer(10)),
                (Selector::Value(integer(1)), integer(20)),
            ],
            default: Some(Box::new(integer(30))),
        },
        Some(u32_type()),
    );
    let (machine, tables) = lower(
        Body {
            assembly_target_requirement: Default::default(),
            slots: scalars(vec![u32_type()]),
            statements: vec![
                Statement::Bind {
                    slot: 0,
                    value: matched,
                },
                returns(slot(0, u32_type())),
            ],
        },
        vec![
            signature(Vec::new(), Some(u32_type())),
            signature(Vec::new(), Some(u32_type())),
        ],
    );
    let calls = machine
        .blocks
        .iter()
        .flat_map(|block| &block.operations)
        .filter(|operation| matches!(operation.kind, OperationKind::Call { .. }))
        .count();
    assert_eq!(calls, 1, "the subject is evaluated once");
    let subject = block(&machine, 1).operations[0].result.scalar().unwrap().id;
    // A test is the subject's one value equal to the arm's literal, and a
    // branch to the arm (true) or the next test (false).
    let test = |raw: u64| {
        let tested = block(&machine, raw);
        let Some(OperationKind::IntegerEqual { left, .. }) =
            tested.operations.last().map(|operation| &operation.kind)
        else {
            panic!("block {raw} ends in an equality test, found {tested:?}");
        };
        assert_eq!(*left, subject);
        let Terminator::Conditional {
            when_true,
            when_false,
            ..
        } = &tested.terminator
        else {
            panic!("block {raw} branches on its test");
        };
        (when_true.target, when_false.target)
    };
    // Blocks: 2 and 3 the first arm and the next test, 4 and 5 the second
    // arm and the wildcard, 6 the join, made once every arm is lowered.
    assert_eq!(test(1), (id(2), id(3)));
    assert_eq!(test(3), (id(4), id(5)));
    let join = block(&machine, 6);
    let [result] = join.parameters.as_slice() else {
        panic!("one result parameter");
    };
    assert_eq!(
        tables.values.get(result.id).unwrap().origin,
        ValueOrigin::BlockParameter {
            block: join.id,
            position: 0,
        }
    );
    for arm in [2, 4, 5] {
        assert!(matches!(
            &block(&machine, arm).terminator,
            Terminator::Jump { target, arguments, .. } if *target == join.id && arguments.len() == 1
        ));
    }
    assert!(matches!(join.terminator, Terminator::Return { value, .. } if value == result.id));
}

#[path = "affine_sharing.rs"]
mod affine_sharing;
#[path = "array_views.rs"]
mod array_views;

#[test]
fn logical_claim_publication_preserves_two_siblings_across_an_ordinary_call() {
    let mut records = IdTable::default();
    records.push(RecordType {
        multiplicity: terminal_psi::StructuralMultiplicity::Linear,
        cleanup: None,
        identity: "linear-token".into(),
        shape: StorageShape::Record(Vec::new()),
        requires: Vec::new(),
        authored_layout: None,
        has_erased_lifetimes: false,
        erased: Vec::new(),
    });
    let token = ValueType::record(id(1));
    records.push(RecordType {
        multiplicity: terminal_psi::StructuralMultiplicity::Affine,
        cleanup: None,
        identity: "independent-token-pair".into(),
        shape: StorageShape::Record(vec![
            RecordField {
                id: id(1),
                identity: "left".into(),
                value_type: token,
                byte_predicates: Default::default(),
            },
            RecordField {
                id: id(2),
                identity: "right".into(),
                value_type: token,
                byte_predicates: Default::default(),
            },
        ]),
        requires: Vec::new(),
        authored_layout: None,
        has_erased_lifetimes: false,
        erased: Vec::new(),
    });
    let pair = ValueType::record(id(2));
    let mut bodies = IdTable::default();
    bodies.push(Body {
        assembly_target_requirement: Default::default(),
        slots: vec![pair],
        statements: vec![returns(place(0, pair))],
    });
    bodies.push(Body {
        assembly_target_requirement: Default::default(),
        slots: vec![token, token],
        statements: vec![returns(Expression {
            call_context: None,
            kind: ExpressionKind::Call {
                callee: id::<MachineId>(1).into(),
                arguments: vec![literal(
                    vec![(0, place(0, token)), (1, place(1, token))],
                    pair,
                )],
                designated: None,
                required_contract: None,
                static_reach_binding: None,
                static_reach_arguments: Vec::new(),
                forwarded_binders: Vec::new(),
                proof_arguments: Vec::new(),
            },
            result: Some(pair),
            source: nowhere(),
        })],
    });
    let mut signatures = IdTable::default();
    signatures.push(shaped(vec![pair], Some(pair)));
    signatures.push(shaped(vec![token, token], Some(pair)));
    let output = crate::lower_bodies(id(2), &bodies, &signatures, &records)
        .expect("the producer can describe two distinct incoming obligations and their transfer");
    for machine in &output.module.machines {
        assert_eq!(machine.entry_claims.len(), 2);
        terminal_semantics::plain_affine::verify_claims_in(&output.module, machine.id)
            .expect("receiving reconstructs the actual sibling transports");
    }
    let caller = &output.module.machines[1];
    let operation = caller
        .operations()
        .find(|operation| operation.kind.direct_callee() == Some(id(1)))
        .unwrap();
    assert_eq!(operation.kind.claim_transfers().len(), 2);
    assert_ne!(
        operation.kind.claim_transfers()[0].claim,
        operation.kind.claim_transfers()[1].claim
    );
    let mut forged = output.module.clone();
    let operation = forged.machines[1]
        .blocks
        .iter_mut()
        .flat_map(|block| &mut block.operations)
        .find(|operation| operation.kind.direct_callee() == Some(id(1)))
        .unwrap();
    match &mut operation.kind {
        OperationKind::CallStructural {
            claim_transfers, ..
        }
        | OperationKind::CallStructuralWithScalarArguments {
            claim_transfers, ..
        } => {
            claim_transfers.pop();
        }
        other => panic!("expected ordinary structural call, got {other:?}"),
    }
    assert!(
        terminal_semantics::plain_affine::verify_claims_in(&forged, id(2)).is_err(),
        "omitting either sibling cannot erase its obligation"
    );
}

/// Storage and claim publication plan machines on several workers in advance,
/// but must apply exactly what planning machine `k` after applying the plans
/// before it yields. Here each machine's plan copies another machine's
/// `attachment`, so an advance plan goes stale once the machine it copied has
/// changed. Machine 3's plan changes nothing, and a plan that copied machine 2
/// does not say what it read.
#[test]
fn machines_planned_on_workers_apply_what_planning_in_order_yields() {
    use semantic_vocabulary::StructuralTypeId;
    let (machine, _) = lower(
        Body {
            assembly_target_requirement: Default::default(),
            slots: scalars(vec![u32_type()]),
            statements: vec![Statement::Bind {
                slot: 0,
                value: integer(4),
            }],
        },
        vec![signature(vec![u32_type()], None)],
    );
    let module = || {
        let mut module = terminal_psi::TerminalModule::declarations();
        for raw in 1..=6 {
            let mut copy = machine.clone();
            copy.id = id(raw);
            module.machines.push(copy);
        }
        module
    };
    // Machine 4 copies a later machine, which nothing changes before its turn.
    const COPIES: [u64; 6] = [2, 1, 1, 6, 2, 4];
    struct Copied {
        read: Vec<MachineId>,
        value: Option<StructuralTypeId>,
    }
    let run = |workers: usize, refuse: Option<u64>| {
        let mut module = module();
        let budget = worker_budget::ExecutionBudget::with_workers(workers).unwrap();
        let result = budget.run(|| {
            crate::lower::machine_order::plan_then_apply(
                &mut module,
                |walks, machine| {
                    let copied = COPIES[machine.id.get() as usize - 1];
                    Copied {
                        read: vec![id(copied)],
                        value: walks.module().machines[copied as usize - 1].attachment,
                    }
                },
                |plan| (plan.read != [id::<MachineId>(2)]).then_some(plan.read.as_slice()),
                |machine, plan| {
                    let raw = machine.id.get();
                    if Some(raw) == refuse {
                        return Err(raw);
                    }
                    if raw != 3 {
                        machine.attachment =
                            Some(id(plan.value.map_or(raw, |value| value.get() + 10)));
                        Ok(true)
                    } else {
                        Ok(false)
                    }
                },
            )
        });
        let attachments = module
            .machines
            .iter()
            .map(|machine| machine.attachment.map(|value| value.get()))
            .collect::<Vec<_>>();
        (result, attachments)
    };
    let in_order = (
        Ok(()),
        vec![Some(1), Some(11), None, Some(4), Some(21), Some(14)],
    );
    assert_eq!(run(1, None), in_order);
    assert_eq!(run(4, None), in_order);
    // The first refusal in machine order ends the loop; nothing after it changes.
    let refused = (Err(4), vec![Some(1), Some(11), None, None, None, None]);
    assert_eq!(run(1, Some(4)), refused);
    assert_eq!(run(4, Some(4)), refused);
}
