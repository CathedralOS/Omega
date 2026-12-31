// Regression test verifying that invariant scalar elimination only merges call operands when every reachable incoming edge supplies the same value.

use super::*;

fn call(values: [ValueId; 3]) -> LegalizedScalarInstruction {
    let plan = dummy_call_plan(vec![ValueShape::integer(8, 8); 3]);
    let arguments = values
        .into_iter()
        .zip(&plan.parameters)
        .map(|(value, placement)| LegalizedScalarArgument::Scalar {
            source: AbstractResult {
                value,
                scalar_type: u64_ty().into(),
            },
            placement: placement.clone(),
        })
        .collect();
    LegalizedScalarInstruction {
        operation: id(18),
        result: None,
        kind: Kind::Call(std::sync::Arc::new(LegalizedScalarCall {
            suspension_crossing: None,
            descriptor_origins: std::sync::Arc::from([]),
            access_bindings: std::sync::Arc::from([]),
            source: NativeCallOrigin::Authored,
            target: AbstractCallTarget::Machine(id(132)),
            call_plan: plan,
            arguments,
            result_placement: None,
            structural_result: None,
            claim_transfers: std::sync::Arc::from([]),
            requirement_obligations: vec![id(3), id(7)].into(),
            crash_continuations: std::sync::Arc::from([]),
        })),
        work: Vec::new().into(),
        effect: EffectLink {
            input: 8,
            output: 9,
        },
        ownership: Vec::new().into(),
    }
}

fn edge(edge: u64, target: u64, pairs: &[(u64, u64)]) -> LegalizedScalarSuccessor {
    LegalizedScalarSuccessor {
        edge: id(edge),
        target: id(target),
        bindings: pairs
            .iter()
            .map(|&(parameter, argument)| ValueBinding {
                parameter: id(parameter),
                argument: id(argument),
                scalar_type: u64_ty().into(),
            })
            .collect(),
        structural_bindings: Vec::new(),
        work: Vec::new().into(),
        cleanup_calls: Vec::new().into(),
    }
}

fn block(number: u64, parameters: &[u64], terminator: Terminator) -> BlockFixture {
    BlockFixture {
        id: id(number),
        parameters: parameters
            .iter()
            .enumerate()
            .map(|(position, &value)| {
                make_block_scalar_param(id(value), id(number), position as u32)
            })
            .collect(),
        structural_parameters: Vec::new().into(),
        instructions: Vec::new(),
        terminator,
    }
}

fn loop_call(left: u64, right: u64) -> FunctionFixture {
    let plan = dummy_call_plan(vec![
        ValueShape::integer(8, 8),
        ValueShape::integer(8, 8),
        ValueShape::integer(1, 1),
        ValueShape::integer(1, 1),
    ]);
    let mut parameters = vec![
        make_scalar_param(id(1), 0, plan.parameters[0].clone()),
        make_scalar_param(id(2), 1, plan.parameters[1].clone()),
    ];
    for position in [2, 3] {
        parameters.push(LegalizedScalarParameter {
            value: id(position as u64 + 1),
            scalar_type: ClosedScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            definition_site: ValueDefinitionSite::FunctionParameter(position),
            placement: plan.parameters[position as usize].clone(),
        });
    }
    let jump = |successor| Terminator::Jump {
        successor,
        effect: effect(),
        ownership: Vec::new().into(),
    };
    // The loop swaps its two values at each backedge. Neither outer
    // parameter is equivalent to a single function parameter. Value 14
    // forwards 35 along the left path to 17, which also has a direct path.
    let mut body = block(
        5,
        &[17],
        cond_term(id(4), edge(6, 19, &[(35, 5), (5, 35)]), edge(7, 24, &[])),
    );
    body.instructions.push(call([id(17), id(5), id(17)]));
    FunctionFixture {
        machine: id(51),
        attachment: None,
        provenance: provenance(),
        call_plan: plan,
        parameters,
        structural: None,
        entry_block: id(1),
        blocks: vec![
            block(1, &[], jump(edge(1, 19, &[(35, 1), (5, 2)]))),
            block(4, &[14], jump(edge(4, 23, &[]))),
            body,
            block(
                19,
                &[35, 5],
                cond_term(id(3), edge(2, 4, &[(14, left)]), edge(3, 5, &[(17, right)])),
            ),
            block(23, &[], jump(edge(5, 5, &[(17, 14)]))),
            block(24, &[], return_unit(id(8))),
        ],
    }
}

#[test]
fn each_reachable_edge_must_supply_the_same_call_operand() {
    for (left, right, expected) in [(35, 35, 35), (5, 5, 5), (5, 35, 17), (35, 5, 17)] {
        let input = loop_call(left, right);
        let function = input.clone().write(&mut Default::default());
        let entry = function.block(id(1)).unwrap().clone();
        let header = function.block(id(19)).unwrap().parameters.clone();
        let backedge = function.block(id(5)).unwrap().terminator.clone();
        let (slab, eliminated) = eliminate(input);
        let function = slab.header();
        let mapping = eliminated.iter().find(|row| row.parameter == id(17));
        assert_eq!(
            mapping.map(|row| row.root),
            (left == right).then(|| id(expected))
        );
        assert!(eliminated.iter().all(|row| row.machine == function.machine));
        let body = function.block(id(5)).unwrap();
        assert_eq!(function.block(id(1)).unwrap(), &entry);
        assert_eq!(function.block(id(19)).unwrap().parameters, header);
        assert_eq!(body.terminator, backedge);
        let rows = slab.rows(function.block_index(body.id).unwrap());
        assert_eq!(rows.len(), 1);
        let row = rows.at(0);
        let expected_call = call([id(expected), id(5), id(expected)]);
        assert_eq!(row.operation, expected_call.operation);
        assert_eq!(row.result, expected_call.result);
        assert_eq!(row.kind().as_ref(), &expected_call.kind);
        assert_eq!(row.work, expected_call.work.as_ref());
        assert_eq!(row.effect, expected_call.effect);
        assert_eq!(row.ownership, expected_call.ownership.as_ref());
        assert_eq!(body.parameters.is_empty(), left == right);

        let Terminator::Jump { successor, .. } = &function.block(id(23)).unwrap().terminator else {
            panic!("missing forwarded edge")
        };

        let Terminator::Conditional { when_false, .. } =
            &function.block(id(19)).unwrap().terminator
        else {
            panic!("missing direct edge")
        };
        if left == right {
            assert!(when_false.bindings.is_empty());
            assert!(successor.bindings.is_empty());
        } else {
            assert_eq!(body.parameters, [make_block_scalar_param(id(17), id(5), 0)]);
            assert_eq!(successor.bindings, edge(5, 5, &[(17, left)]).bindings);
            assert_eq!(when_false.bindings, edge(3, 5, &[(17, right)]).bindings);
        }
    }
}
