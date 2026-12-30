// Regression and exhaustive-oracle tests for `aegraph` DAG sharing, exact
// arithmetic proof preservation, and selected value-range propagation.
use super::*;
use register_environment::baseline_target_register_environment;
use target::NativeTarget;

#[test]
fn consumers_read_the_live_copy_after_its_input_can_be_overwritten() {
    for target in [NativeTarget::linux_x64(), NativeTarget::linux_arm64()] {
        let environment = baseline_target_register_environment(target).unwrap();
        let keys = environment.selected_keys();
        let rows = EmitRows::resolve(&environment, &keys, target.architecture).unwrap();
        let register_class = environment
            .constraint(keys.materialize_i64)
            .unwrap()
            .operands[0]
            .class;
        let copy = |source, destination| {
            rows.build_copy(
                VirtualRegisterId(source),
                VirtualRegisterId(destination),
                SelectedInstructionId(destination - 2),
                SelectedInstructionProvenance::default(),
            )
        };
        let region = [
            copy(0, 2),
            copy(2, 3),
            rows.build_instruction(
                ENode::Add(EClassId(3), EClassId(1)),
                VirtualRegisterId(4),
                SelectedInstructionId(2),
                SelectedInstructionProvenance::default(),
                |child| Some(VirtualRegisterId(child.0)),
            )
            .unwrap(),
        ];
        let (output, _) = RegionScratch::new(5)
            .optimize_pure_region(
                &region,
                RegionContext {
                    known_flags: None,
                    virtual_register_capacity: 5,
                    total_uses: &[1, 1, 1, 2, 1],
                    known_consts: &[None; 5],
                    entry_ranges: &[None; 5],
                    entry_range_lanes: None,
                    is_vec128: &[false; 5],
                    banks: &[Some(crate::aegraph::RegFileClass::Gpr); 5],
                    features: selected_instruction_analyses::AvailableFeatures::Aarch64(
                        target::Aarch64FeatureSet::BASELINE_AARCH64,
                    ),
                    emit_rows: &rows,
                    model: &TargetCostModel::for_architecture(target.architecture),
                    gpr64_class: register_class,
                },
                (&mut 3, &mut 5),
                &mut Vec::new(),
                #[cfg(feature = "dag-bytes")]
                None,
            )
            .unwrap();
        assert_eq!(output.len(), 2);
        assert_eq!(output[0].kind, SelectedInstructionKind::CopyI64);
        assert_eq!(output[0].operands[0].virtual_register, VirtualRegisterId(0));
        assert_eq!(output[0].operands[1].virtual_register, VirtualRegisterId(3));
        let mut inputs = output[1].operands[..2]
            .iter()
            .map(|operand| operand.virtual_register.0)
            .collect::<Vec<_>>();
        inputs.sort_unstable();
        assert_eq!(inputs, [1, 3]);
        assert_eq!(output[1].operands[2].virtual_register, VirtualRegisterId(4));
    }
}

#[test]
fn overlapping_inputs_can_use_a_proved_literal_or_keep_the_preservation_move() {
    for target in [NativeTarget::linux_x64(), NativeTarget::linux_arm64()] {
        let environment = baseline_target_register_environment(target).unwrap();
        let keys = environment.selected_keys();
        let rows = EmitRows::resolve(&environment, &keys, target.architecture).unwrap();
        let register_class = environment
            .constraint(keys.materialize_i64)
            .unwrap()
            .operands[0]
            .class;
        // Save input 1 before writing either live destination. Both inputs
        // die before or at the first output, so neither can be moved first.
        let region = [(1, 2), (0, 3), (2, 4)].map(|(source, destination)| {
            rows.build_copy(
                VirtualRegisterId(source),
                VirtualRegisterId(destination),
                SelectedInstructionId(destination - 2),
                SelectedInstructionProvenance::default(),
            )
        });
        let optimize = |literal| {
            RegionScratch::new(5).optimize_pure_region(
                &region,
                RegionContext {
                    known_flags: None,
                    virtual_register_capacity: 5,
                    total_uses: &[1; 5],
                    known_consts: &[literal, None, None, None, None],
                    entry_ranges: &[None; 5],
                    entry_range_lanes: None,
                    is_vec128: &[false; 5],
                    banks: &[Some(crate::aegraph::RegFileClass::Gpr); 5],
                    features: selected_instruction_analyses::AvailableFeatures::Aarch64(
                        target::Aarch64FeatureSet::BASELINE_AARCH64,
                    ),
                    emit_rows: &rows,
                    model: &TargetCostModel::for_architecture(target.architecture),
                    gpr64_class: register_class,
                },
                (&mut 3, &mut 5),
                &mut Vec::new(),
                #[cfg(feature = "dag-bytes")]
                None,
            )
        };
        assert!(optimize(None).is_none());
        let (output, _) = optimize(Some(7)).unwrap();
        assert_eq!(output.len(), 2);
        assert_eq!(output[0].kind, SelectedInstructionKind::CopyI64);
        assert_eq!(output[0].operands[0].virtual_register, VirtualRegisterId(1));
        assert_eq!(output[0].operands[1].virtual_register, VirtualRegisterId(4));
        assert_eq!(
            output[1].kind,
            SelectedInstructionKind::MaterializeI64 {
                value: selected_instructions::SelectedInt64Immediate::unsigned(7)
            }
        );
        assert_eq!(output[1].operands[0].virtual_register, VirtualRegisterId(3));
    }
}

#[test]
fn a_shared_internal_literal_does_not_prevent_a_shorter_subtraction() {
    let target = NativeTarget::linux_x64();
    let environment = baseline_target_register_environment(target).unwrap();
    let keys = environment.selected_keys();
    let rows = EmitRows::resolve(&environment, &keys, target.architecture).unwrap();
    let register_class = environment
        .constraint(keys.materialize_i64)
        .unwrap()
        .operands[0]
        .class;
    let region = [
        (ENode::Const(1), 2),
        (ENode::Sub(EClassId(0), EClassId(2)), 3),
        (
            ENode::AddShiftedLeft {
                base: EClassId(1),
                index: EClassId(2),
                shift: 2,
            },
            4,
        ),
    ]
    .map(|(node, destination)| {
        rows.build_instruction(
            node,
            VirtualRegisterId(destination),
            SelectedInstructionId(destination - 2),
            SelectedInstructionProvenance::default(),
            |child| Some(VirtualRegisterId(child.0)),
        )
        .unwrap()
    });
    let (output, _) = RegionScratch::new(5)
        .optimize_pure_region(
            &region,
            RegionContext {
                known_flags: None,
                virtual_register_capacity: 5,
                total_uses: &[1, 1, 2, 1, 1],
                known_consts: &[None; 5],
                entry_ranges: &[None; 5],
                entry_range_lanes: None,
                is_vec128: &[false; 5],
                banks: &[Some(crate::aegraph::RegFileClass::Gpr); 5],
                features: selected_instruction_analyses::AvailableFeatures::Aarch64(
                    target::Aarch64FeatureSet::BASELINE_AARCH64,
                ),
                emit_rows: &rows,
                model: &TargetCostModel::for_architecture(target.architecture),
                gpr64_class: register_class,
            },
            (&mut 3, &mut 5),
            &mut Vec::new(),
            #[cfg(feature = "dag-bytes")]
            None,
        )
        .unwrap();
    // Both consumers can encode the literal directly. Neither needs a
    // register holding one, even though the original region shared it.
    assert_eq!(output.len(), 2);
    assert!(output.iter().any(|row| matches!(
        row.kind,
        SelectedInstructionKind::WrappingAddI64Immediate { offset: 4 }
    ) && row.operands[0].virtual_register == VirtualRegisterId(1)
        && row.operands.last().unwrap().virtual_register == VirtualRegisterId(4)));
    assert!(output.iter().any(|row| matches!(
        row.kind,
        SelectedInstructionKind::WrappingSubtractI64Immediate {
            immediate: selected_instructions::SelectedInt64Immediate::UNSIGNED_ONE
        } | SelectedInstructionKind::WrappingAddI64Immediate { offset: -1 }
    ) && row.operands[0].virtual_register == VirtualRegisterId(0)
        && row.operands.last().unwrap().virtual_register == VirtualRegisterId(3)));
}

#[test]
fn repeated_small_literals_can_copy_the_first_destination_on_x86() {
    let target = NativeTarget::linux_x64();
    let environment = baseline_target_register_environment(target).unwrap();
    let keys = environment.selected_keys();
    let rows = EmitRows::resolve(&environment, &keys, target.architecture).unwrap();
    let register_class = environment
        .constraint(keys.materialize_i64)
        .unwrap()
        .operands[0]
        .class;
    let region = [0, 1, 2].map(|destination| {
        rows.build_instruction(
            ENode::Const(3),
            VirtualRegisterId(destination),
            SelectedInstructionId(destination),
            SelectedInstructionProvenance::default(),
            |_| None,
        )
        .unwrap()
    });
    let (output, _) = RegionScratch::new(3)
        .optimize_pure_region(
            &region,
            RegionContext {
                known_flags: None,
                virtual_register_capacity: 3,
                total_uses: &[1; 3],
                known_consts: &[None; 3],
                entry_ranges: &[None; 3],
                entry_range_lanes: None,
                is_vec128: &[false; 3],
                banks: &[Some(crate::aegraph::RegFileClass::Gpr); 3],
                features: selected_instruction_analyses::AvailableFeatures::Aarch64(
                    target::Aarch64FeatureSet::BASELINE_AARCH64,
                ),
                emit_rows: &rows,
                model: &TargetCostModel::for_architecture(target.architecture),
                gpr64_class: register_class,
            },
            (&mut 3, &mut 3),
            &mut Vec::new(),
            #[cfg(feature = "dag-bytes")]
            None,
        )
        .unwrap();
    assert_eq!(output.len(), 3);
    assert_eq!(output[0].kind, region[0].kind);
    for (row, destination) in output[1..].iter().zip([1, 2]) {
        assert_eq!(row.kind, SelectedInstructionKind::CopyI64);
        assert_eq!(row.operands[0].virtual_register, VirtualRegisterId(0));
        assert_eq!(
            row.operands[1].virtual_register,
            VirtualRegisterId(destination)
        );
    }
}

#[test]
fn repeated_live_outputs_charge_the_preservation_copy() {
    for target in [NativeTarget::linux_x64(), NativeTarget::linux_arm64()] {
        let environment = baseline_target_register_environment(target).unwrap();
        let keys = environment.selected_keys();
        let rows = EmitRows::resolve(&environment, &keys, target.architecture).unwrap();
        let class = environment
            .constraint(keys.materialize_i64)
            .unwrap()
            .operands[0]
            .class;
        let region = [1, 2].map(|destination| {
            rows.build_copy(
                VirtualRegisterId(0),
                VirtualRegisterId(destination),
                SelectedInstructionId(destination - 1),
                SelectedInstructionProvenance::default(),
            )
        });
        // The schedule has one free input. Issuing the two output copies
        // through a scratch would turn two instructions into three.
        let mut registers = Vec::new();
        let proposal = RegionScratch::new(3).optimize_pure_region(
            &region,
            RegionContext {
                known_flags: None,
                virtual_register_capacity: 3,
                total_uses: &[2, 1, 1],
                known_consts: &[None; 3],
                entry_ranges: &[None; 3],
                entry_range_lanes: None,
                is_vec128: &[false; 3],
                banks: &[Some(crate::aegraph::RegFileClass::Gpr); 3],
                features: selected_instruction_analyses::AvailableFeatures::Aarch64(
                    target::Aarch64FeatureSet::BASELINE_AARCH64,
                ),
                emit_rows: &rows,
                model: &TargetCostModel::for_architecture(target.architecture),
                gpr64_class: class,
            },
            (&mut 2, &mut 3),
            &mut registers,
            #[cfg(feature = "dag-bytes")]
            None,
        );
        assert!(proposal.is_none());
        assert!(registers.is_empty());
    }
}

#[test]
fn a_rejoined_diamond_compares_shared_and_fused_encodings() {
    use selected_instructions::SelectedInstructionKind::*;
    for target in [NativeTarget::macos_arm64(), NativeTarget::linux_x64()] {
        let environment = baseline_target_register_environment(target).unwrap();
        let keys = environment.selected_keys();
        // Two separately computed products become one class during graph construction.
        let instructions = [
            (WrappingMultiplyI64, keys.multiply_i64, [0, 1, 4]),
            (WrappingMultiplyI64, keys.multiply_i64, [0, 1, 5]),
            (WrappingAddI64, keys.add_i64, [4, 2, 6]),
            (WrappingAddI64, keys.add_i64, [5, 3, 7]),
            (BitwiseXorI64, keys.subtract_i64, [6, 7, 8]),
        ]
        .into_iter()
        .enumerate()
        .map(|(index, (kind, constraint, registers))| {
            let row = environment.constraint(constraint).unwrap();
            SelectedInstruction {
                id: SelectedInstructionId(index as u32),
                kind,
                constraint,
                operands: make_operands(row, &registers.map(VirtualRegisterId)).into(),
                implicit_uses: (row.implicit_uses.as_slice()).into(),
                implicit_defs: (row.implicit_defs.as_slice()).into(),
                clobbers: (row.clobbers.as_slice()).into(),
                provenance: SelectedInstructionProvenance::default(),
            }
        })
        .collect();
        let (mut function, environment, keys, class) =
            super::tests::build_single_block_fn(target, 4, 5, instructions, VirtualRegisterId(8));
        assert!(optimize_function_aegraph(
            &mut function,
            &environment,
            &keys,
            class,
            None
        ));
        selected_instructions::verify_selected_function_invariants(&function).unwrap();
        let kinds = function.blocks[0]
            .instructions
            .iter()
            .map(|instruction| &instruction.kind)
            .collect::<Vec<_>>();
        let bytes =
            byte_cost::sequence_bytes(target.architecture, &function.blocks[0].instructions)
                .unwrap();
        if target.architecture == Architecture::Aarch64 {
            // A shared product has lower summed latency (checked separately
            // below), but the two fused forms save a word and a dependency.
            assert_eq!(kinds, [&MultiplyAddI64, &MultiplyAddI64, &BitwiseXorI64]);
            assert_eq!(bytes, 12);
        } else {
            assert_eq!(
                kinds,
                [
                    &WrappingMultiplyI64,
                    &WrappingAddI64,
                    &WrappingAddI64,
                    &BitwiseXorI64
                ]
            );
            assert_eq!(bytes, 7 + 4 + 4 + 6);
        }
    }
}

fn optimum(graph: &AeGraph, model: &TargetCostModel, roots: &[EClassId]) -> u32 {
    dag_oracle::optimum(graph, model, roots).expect("small fixture must stay within oracle bounds")
}

fn example(
    target: NativeTarget,
    products: u32,
    shifts: u32,
    join: bool,
) -> (AeGraph, Vec<EClassId>) {
    let environment = baseline_target_register_environment(target).unwrap();
    let keys = environment.selected_keys();
    let rows = EmitRows::resolve(&environment, &keys, target.architecture).unwrap();
    let mut graph = AeGraph::with_capacity(32);
    let input = |graph: &mut AeGraph| {
        let register = VirtualRegisterId(graph.class_count() as u32);
        graph.add(ENode::External(register))
    };
    let mut roots = Vec::new();
    if products > 0 {
        let left = input(&mut graph);
        let right = input(&mut graph);
        let product = graph.add(ENode::Mul(left, right));
        for _ in 0..products {
            let bias = input(&mut graph);
            roots.push(graph.add(ENode::Add(product, bias)));
        }
    }
    if shifts > 0 {
        let index = input(&mut graph);
        let shifted = graph.add(ENode::ShlImm(index, 3));
        for _ in 0..shifts {
            let base = input(&mut graph);
            roots.push(graph.add(ENode::Add(shifted, base)));
        }
    }
    if join {
        let result = roots
            .into_iter()
            .reduce(|left, right| graph.add(ENode::Xor(left, right)))
            .unwrap();
        roots = vec![result];
    }
    rewrites::saturate(
        &mut graph,
        rows.rewrite_caps(&[], None),
        MAX_SATURATION_ITERS,
    );
    (graph, roots)
}

fn score(
    graph: &AeGraph,
    model: &TargetCostModel,
    roots: &[EClassId],
    plan: &DpExtraction,
) -> (u32, u32, usize) {
    let mut depths = vec![0; graph.class_count()];
    let mut work = 0;
    let mut count = 0;
    for class in plan.schedule_roots(graph, roots) {
        let node = graph.node(plan.class_cost(graph, class).unwrap().best_node);
        let latency = model.node_latency(node);
        let (children, arity) = node.children();
        depths[class.0 as usize] = latency
            + children[..arity]
                .iter()
                .map(|&child| depths[graph.find_const(child).0 as usize])
                .max()
                .unwrap_or(0);
        work += latency;
        count += usize::from(latency != 0);
    }
    (work, depths.into_iter().max().unwrap(), count)
}

#[test]
fn shared_product_survives_a_single_output_and_independent_shift_folding() {
    let model = TargetCostModel::for_architecture(Architecture::Aarch64);
    for (shifts, join, expected) in [(0, true, (6, 5, 4)), (2, false, (7, 4, 5))] {
        let (graph, roots) = example(NativeTarget::macos_arm64(), 2, shifts, join);
        let tree = DpExtraction::solve(&graph, &model);
        let (tree_work, tree_depth, tree_count) = score(&graph, &model, &roots, &tree);
        let plan = DpExtraction::solve_roots(&graph, &model, &roots);
        assert_eq!(optimum(&graph, &model, &roots), expected.0);
        assert_eq!(score(&graph, &model, &roots, &plan), expected);
        // Sharing wins on work here, but costs a node and a dependency.
        // A lower work score alone cannot establish a speedup.
        assert_eq!(tree_work, expected.0 + 1);
        assert_eq!(tree_depth + 1, expected.1);
        assert_eq!(tree_count + 1, expected.2);
    }
}

#[test]
fn compare_small_rewritten_graphs_to_exhaustive_selection() {
    let mut failures = Vec::new();
    for target in [NativeTarget::macos_arm64(), NativeTarget::linux_x64()] {
        let model = TargetCostModel::for_architecture(target.architecture);
        let mut cases = 0;
        let mut tree_misses = 0;
        let mut tree_gap = 0;
        let mut misses = 0;
        let mut gap = 0;
        for products in 0..=3 {
            for shifts in 0..=3 {
                for join in [false, true] {
                    if products + shifts <= u32::from(join) {
                        continue;
                    }
                    let (graph, roots) = example(target, products, shifts, join);
                    let best = optimum(&graph, &model, &roots);
                    let tree = DpExtraction::solve(&graph, &model);
                    let tree_work = score(&graph, &model, &roots, &tree).0;
                    let plan = DpExtraction::solve_roots(&graph, &model, &roots);
                    let actual = score(&graph, &model, &roots, &plan).0;
                    assert!(actual >= best);
                    assert!(tree_work >= best);
                    tree_misses += usize::from(tree_work > best);
                    tree_gap += tree_work - best;
                    cases += 1;
                    misses += usize::from(actual > best);
                    gap += actual - best;
                    if actual != best {
                        failures.push((target.architecture, products, shifts, join, actual, best));
                    }
                }
            }
        }
        eprintln!(
            "{:?}: {cases} examples, tree misses {tree_misses}, excess {tree_gap}, sharing misses {misses}, excess {gap}",
            target.architecture
        );
        assert_eq!(cases, 28);
    }
    assert!(
        failures.is_empty(),
        "(architecture, products, shifts, join, actual, optimum): {failures:?}"
    );
}

#[test]
fn arm64_checked_immediates_keep_proof_only_on_matching_arithmetic() {
    let mut facts = selected_instructions::SelectedPayloads::default();
    use SelectedInstructionKind as Kind;
    let target = NativeTarget::linux_arm64();
    let environment = baseline_target_register_environment(target).unwrap();
    let keys = environment.selected_keys();
    let rows = EmitRows::resolve(&environment, &keys, target.architecture).unwrap();
    let obligation = semantic_vocabulary::ObligationId::new(1).unwrap();
    let accepted_fact = facts
        .exact_facts
        .push(optimization_core::AcceptedObligationFactIdentity::from_bytes([53; 32]));
    let immediate = IntegerValue::Unsigned(41 << 12);
    for (node, checked, expected) in [
        (
            ENode::Add(EClassId(1), EClassId(0)),
            Kind::ExactAddI64 {
                obligation,
                accepted_fact,
            },
            Kind::ExactAddI64Immediate {
                immediate: selected_instructions::SelectedInt64Immediate::from_integer_value(
                    immediate,
                )
                .expect("selected immediate fits 64 bits"),
                obligation,
                accepted_fact,
            },
        ),
        (
            ENode::Sub(EClassId(0), EClassId(1)),
            Kind::ExactSubtractI64 {
                obligation,
                accepted_fact,
            },
            Kind::ExactSubtractI64Immediate {
                immediate: selected_instructions::SelectedInt64Immediate::from_integer_value(
                    immediate,
                )
                .expect("selected immediate fits 64 bits"),
                obligation,
                accepted_fact,
            },
        ),
    ] {
        let build = |node, destination| {
            rows.build_instruction(
                node,
                VirtualRegisterId(destination),
                SelectedInstructionId(destination - 1),
                SelectedInstructionProvenance::default(),
                |child| Some(VirtualRegisterId(child.0)),
            )
            .unwrap()
        };
        let literal = build(ENode::Const(41 << 12), 1);
        let mut arithmetic = build(node, 2);
        arithmetic.kind = checked;
        let (mut function, environment, keys, class) = tests::build_single_block_fn(
            target,
            1,
            2,
            vec![literal, arithmetic],
            VirtualRegisterId(2),
        );
        function.payloads = facts.clone();
        optimize_function_aegraph(&mut function, &environment, &keys, class, None);
        selected_instructions::verify_selected_function_invariants(&function).unwrap();
        let selected = &function.blocks[0].instructions;
        assert_eq!(selected.len(), 1);
        assert_eq!(selected[0].kind, expected);
    }
    let mut graph = AeGraph::with_capacity(4);
    let source = graph.add(ENode::External(VirtualRegisterId(0)));
    let literal = graph.add(ENode::Const(41 << 12));
    for other in [
        ENode::SubImm(source, 42 << 12),
        ENode::AddImm(source, 41 << 12),
        ENode::SubImm(literal, 41 << 12),
    ] {
        assert_eq!(
            checked_arithmetic_kind(
                &graph,
                ENode::Sub(source, literal),
                other,
                obligation,
                accepted_fact
            ),
            None
        );
    }
}

#[test]
fn arm64_immediate_graph_preserves_magnitudes_and_register_alternatives() {
    let target = NativeTarget::linux_arm64();
    let environment = baseline_target_register_environment(target).unwrap();
    let rows = EmitRows::resolve(
        &environment,
        &environment.selected_keys(),
        target.architecture,
    )
    .unwrap();
    let input = EClassId(0);
    let magnitude = 4095 << 12;
    for node in [
        ENode::AddImm(input, magnitude),
        ENode::SubImm(input, magnitude as u32),
    ] {
        assert!(rows.can_emit_node(node, &[]));
        let selected = rows
            .build_instruction(
                node,
                VirtualRegisterId(1),
                SelectedInstructionId(0),
                SelectedInstructionProvenance::default(),
                |child| Some(VirtualRegisterId(child.0)),
            )
            .unwrap();
        assert!(is_pure_aegraph_inst(
            &selected,
            &[0, 1],
            &[Some(RegFileClass::Gpr); 2],
            selected_instruction_analyses::AvailableFeatures::None,
            &[false; 2],
            &[],
            &[],
            &rows
        ));
    }
    for value in [4097, 4096 << 12] {
        assert!(!rows.can_emit_node(ENode::SubImm(input, value), &[]));
        assert!(!rows.can_emit_node(ENode::AddImm(input, -(value as i32)), &[]));
    }

    let mut graph = AeGraph::with_capacity(32);
    let source = graph.add(ENode::External(VirtualRegisterId(0)));
    let constant = graph.add(ENode::Const(41 << 12));
    let difference = graph.add(ENode::Sub(source, constant));
    let page = graph.add(ENode::SubImm(difference, 4096));
    let mixed = graph.add(ENode::SubImm(difference, 1));
    let added = graph.add(ENode::AddImm(source, 16 << 12));
    let one = graph.add(ENode::Const(1));
    let near_page = graph.add(ENode::Sub(added, one));
    rewrites::saturate(
        &mut graph,
        rows.rewrite_caps(&[], None),
        MAX_SATURATION_ITERS,
    );
    let contains = |class, node| {
        graph
            .class_nodes(class)
            .iter()
            .any(|&index| graph.node(index) == node)
    };
    assert!(contains(difference, ENode::Sub(source, constant)));
    assert!(contains(difference, ENode::SubImm(source, 41 << 12)));
    assert!(contains(page, ENode::SubImm(source, 42 << 12)));
    assert!(!contains(near_page, ENode::AddImm(source, 65_535)));
    assert!(!contains(mixed, ENode::SubImm(source, (41 << 12) + 1)));
    assert!(!contains(mixed, ENode::AddImm(source, -((41 << 12) + 1))));
}

#[test]
fn exact_subtract_immediate_1023_prefers_exact_over_equal_cost_negative_add() {
    let mut facts = selected_instructions::SelectedPayloads::default();
    use SelectedInstructionKind as Kind;
    let target = NativeTarget::linux_x64();
    let environment = baseline_target_register_environment(target).unwrap();
    let keys = environment.selected_keys();
    let rows = EmitRows::resolve(&environment, &keys, target.architecture).unwrap();
    let obligation = semantic_vocabulary::ObligationId::new(6).unwrap();
    let accepted_fact = facts
        .exact_facts
        .push(optimization_core::AcceptedObligationFactIdentity::from_bytes([19; 32]));
    let build = |node, destination| {
        rows.build_instruction(
            node,
            VirtualRegisterId(destination),
            SelectedInstructionId(destination - 1),
            SelectedInstructionProvenance::default(),
            |child| Some(VirtualRegisterId(child.0)),
        )
        .unwrap()
    };
    let literal = build(ENode::Const(1023), 1);
    let mut subtract = build(ENode::Sub(EClassId(0), EClassId(1)), 2);
    subtract.kind = Kind::ExactSubtractI64 {
        obligation,
        accepted_fact,
    };
    let (mut function, environment, keys, class) =
        tests::build_single_block_fn(target, 1, 2, vec![literal, subtract], VirtualRegisterId(2));
    function.payloads = facts;
    optimize_function_aegraph(&mut function, &environment, &keys, class, None);
    selected_instructions::verify_selected_function_invariants(&function).unwrap();
    let selected = &function.blocks[0].instructions;
    assert_eq!(selected.len(), 1);
    assert_eq!(
        selected[0].kind,
        Kind::ExactSubtractI64Immediate {
            immediate: selected_instructions::SelectedInt64Immediate::unsigned(1023),
            obligation,
            accepted_fact,
        }
    );
}

#[test]
fn duplicate_live_out_exact_adds_preserve_both_proof_tokens() {
    let mut facts = selected_instructions::SelectedPayloads::default();
    use SelectedInstructionKind as Kind;
    let target = NativeTarget::linux_x64();
    let environment = baseline_target_register_environment(target).unwrap();
    let keys = environment.selected_keys();
    let rows = EmitRows::resolve(&environment, &keys, target.architecture).unwrap();
    let first_obligation = semantic_vocabulary::ObligationId::new(1).unwrap();
    let first_fact = facts
        .exact_facts
        .push(optimization_core::AcceptedObligationFactIdentity::from_bytes([53; 32]));
    let second_obligation = semantic_vocabulary::ObligationId::new(2).unwrap();
    let second_fact = facts
        .exact_facts
        .push(optimization_core::AcceptedObligationFactIdentity::from_bytes([110; 32]));

    let literal = rows
        .build_instruction(
            ENode::Const(65536),
            VirtualRegisterId(1),
            SelectedInstructionId(0),
            SelectedInstructionProvenance::default(),
            |_| None,
        )
        .unwrap();
    let mut first_add = rows
        .build_instruction(
            ENode::AddImm(EClassId(0), 65536),
            VirtualRegisterId(2),
            SelectedInstructionId(1),
            SelectedInstructionProvenance::default(),
            |_| Some(VirtualRegisterId(0)),
        )
        .unwrap();
    first_add.kind = Kind::ExactAddI64Immediate {
        immediate: selected_instructions::SelectedInt64Immediate::unsigned(65536),
        obligation: first_obligation,
        accepted_fact: first_fact,
    };
    let mut second_add = rows
        .build_instruction(
            ENode::Add(EClassId(0), EClassId(1)),
            VirtualRegisterId(3),
            SelectedInstructionId(2),
            SelectedInstructionProvenance::default(),
            |child| Some(VirtualRegisterId(child.0)),
        )
        .unwrap();
    second_add.kind = Kind::ExactAddI64 {
        obligation: second_obligation,
        accepted_fact: second_fact,
    };
    let mut dead_extra = rows
        .build_instruction(
            ENode::AddImm(EClassId(0), 0),
            VirtualRegisterId(4),
            SelectedInstructionId(3),
            SelectedInstructionProvenance::default(),
            |_| Some(VirtualRegisterId(0)),
        )
        .unwrap();
    dead_extra.kind = Kind::WrappingAddI64Immediate { offset: 0 };

    let compare_row = environment
        .constraint(keys.compare_i64)
        .expect("compare row");
    let barrier = SelectedInstruction {
        id: SelectedInstructionId(4),
        kind: Kind::CompareI64,
        constraint: keys.compare_i64,
        operands: (vec![
            selected_instructions::SelectedOperand {
                operand: 0,
                virtual_register: VirtualRegisterId(2),
                class: compare_row.operands[0].class,
                access: RegisterOperandAccess::Use,
                fixed_view: compare_row.operands[0].fixed_view,
                tied_to: compare_row.operands[0].tied_to,
                early_clobber: compare_row.operands[0].early_clobber,
            },
            selected_instructions::SelectedOperand {
                operand: 1,
                virtual_register: VirtualRegisterId(3),
                class: compare_row.operands[1].class,
                access: RegisterOperandAccess::Use,
                fixed_view: compare_row.operands[1].fixed_view,
                tied_to: compare_row.operands[1].tied_to,
                early_clobber: compare_row.operands[1].early_clobber,
            },
        ])
        .into(),
        implicit_uses: (compare_row.implicit_uses.as_slice()).into(),
        implicit_defs: (compare_row.implicit_defs.as_slice()).into(),
        clobbers: (compare_row.clobbers.as_slice()).into(),
        provenance: SelectedInstructionProvenance::default(),
    };

    let (mut function, environment, keys, class) = tests::build_single_block_fn(
        target,
        1,
        4,
        vec![literal, first_add, second_add, dead_extra, barrier],
        VirtualRegisterId(2),
    );
    function.payloads = facts;
    #[cfg(feature = "dag-bytes")]
    let stage = byte_sites::function_snapshot(target.architecture, &function, None);
    optimize_function_aegraph(&mut function, &environment, &keys, class, None);
    #[cfg(feature = "dag-bytes")]
    byte_sites::function_snapshot(target.architecture, &function, Some(stage));
    selected_instructions::verify_selected_function_invariants(&function).unwrap();

    let retained_obligations: Vec<_> = function.blocks[0]
        .instructions
        .iter()
        .filter_map(|instruction| {
            if let Kind::ExactAddI64 {
                obligation,
                accepted_fact,
            }
            | Kind::ExactAddI64Immediate {
                obligation,
                accepted_fact,
                ..
            } = instruction.kind
            {
                Some((obligation, accepted_fact))
            } else {
                None
            }
        })
        .collect();
    assert!(
        retained_obligations.contains(&(first_obligation, first_fact)),
        "first exact add token must be preserved: {retained_obligations:?}"
    );
    assert!(
        retained_obligations.contains(&(second_obligation, second_fact)),
        "second duplicate live-out exact add token must be preserved: {retained_obligations:?}"
    );
}

fn extend_byte_then_invert(
    target: NativeTarget,
    copy_input: bool,
) -> (
    SelectedFunction,
    ValidatedTargetRegisterEnvironment,
    SelectedConstraintKeys,
    RegisterClassId,
) {
    let environment = baseline_target_register_environment(target).unwrap();
    let keys = environment.selected_keys();
    let rows = EmitRows::resolve(&environment, &keys, target.architecture).unwrap();

    let mut body = Vec::new();
    if copy_input {
        body.push(rows.build_copy(
            VirtualRegisterId(0),
            VirtualRegisterId(1),
            SelectedInstructionId(0),
            SelectedInstructionProvenance::default(),
        ));
    }
    let input = u32::from(copy_input);
    for node in [
        ENode::Zext(EClassId(input), 8),
        ENode::Not(EClassId(input + 1)),
    ] {
        let index = body.len() as u32;
        body.push(
            rows.build_instruction(
                node,
                VirtualRegisterId(index + 1),
                SelectedInstructionId(index),
                SelectedInstructionProvenance::default(),
                |child| Some(VirtualRegisterId(child.0)),
            )
            .unwrap(),
        );
    }
    tests::build_single_block_fn(target, 1, input + 2, body, VirtualRegisterId(input + 2))
}

fn selected_input_range(input: u32, upper: i128) -> selected_instructions::SelectedValueRanges {
    selected_instructions::SelectedValueRanges {
        register_ranges: std::sync::Arc::from([(
            VirtualRegisterId(input),
            operation_evidence::value_ranges::ValueRange::new(0, upper).unwrap(),
        )]),
        block_offsets: std::sync::Arc::from([]),
        block_entries: std::sync::Arc::from([]),
    }
}

fn byte_extension_program(
    target: NativeTarget,
    copy_input: bool,
    ranges: selected_instructions::SelectedValueRanges,
) -> (
    selected_instructions::SelectedProgram,
    ValidatedTargetRegisterEnvironment,
) {
    use std::sync::Arc;

    let (function, environment, _, _) = extend_byte_then_invert(target, copy_input);
    let mut plan = (*selected_instructions::test_support::placeholder_plan(1)).clone();
    plan.target = target;
    plan.entry = function.machine;
    plan.contracts = Arc::new(
        crate::machine_fixture::native_contracts(target, function.machine)
            .with_selected_value_ranges(vec![(function.machine, Arc::new(ranges))]),
    );
    plan.functions = vec![function].into();
    let program = selected_instructions::SelectedProgram {
        work_schedule: plan.work_schedule,
        plan: Arc::new(plan),
        optimization_unit: optimization_core::OptimizationUnitIdentity::from_bytes([2; 32]),
    };
    (program, environment)
}

#[test]
fn baseline_graph_uses_selected_ranges_only_when_the_word_fits() {
    use crate::selected_rewrites::structural_rewrites::checks;
    use optimization_core::{Optimization, OptimizationSelections};
    use selected_instructions::{SelectedInstructionKind as Kind, StagedOptimizedCustodyCore};

    let target = NativeTarget::linux_x64();
    let required = [Kind::ZeroExtendU8, Kind::BitwiseNotI64];

    // Empty selection must NOT run implicit aegraph extraction, leaving the
    // redundant ZeroExtendU8 untouched even when the word fits in 0..=255.
    for copy_input in [false, true] {
        let input = u32::from(copy_input);
        let (mut program, environment) =
            byte_extension_program(target, copy_input, selected_input_range(input, 255));
        crate::selected_rewrites::vector_promotion::normalize_baseline_addressing(
            &mut program,
            &environment,
            &OptimizationSelections::default(),
        )
        .unwrap();
        let normalized = program.plan.function(program.plan.entry).unwrap();
        selected_instructions::verify_selected_function_invariants(normalized).unwrap();
        let kinds = normalized.blocks[0]
            .instructions
            .iter()
            .map(|row| row.kind)
            .collect::<Vec<_>>();
        let expected_untouched: &[Kind] = if copy_input {
            &[Kind::CopyI64, Kind::ZeroExtendU8, Kind::BitwiseNotI64]
        } else {
            &required
        };
        assert_eq!(kinds, expected_untouched);
    }

    // Explicit graph selection uses selected ranges only when the word fits.
    let selections =
        OptimizationSelections::new([Optimization::SelectedBoundedExactExtraction]).unwrap();
    let run_graph = |copy_input, ranges| {
        let (program, environment) = byte_extension_program(target, copy_input, ranges);
        let custody = StagedOptimizedCustodyCore {
            psi: program.plan.psi,
            target,
            entry: program.plan.entry,
            selection: optimization_core::OptimizationSelectionIdentity::from_bytes([4; 32]),
            budget_per_pass: optimization_core::OptimizationWorkBudget::new(1, 1, 1, 1, 1).unwrap(),
            optimization_unit: program.optimization_unit,
            work_schedule: program.work_schedule,
            register_environment: environment.identity(),
        };
        let run = checks::run_structural_rewrites(&program, custody, &environment, &selections)
            .unwrap()
            .unwrap();
        let output = run.output();
        let rewritten = output.function(output.entry).unwrap();
        selected_instructions::verify_selected_function_invariants(rewritten).unwrap();
        rewritten.blocks[0]
            .instructions
            .iter()
            .map(|row| row.kind)
            .collect::<Vec<_>>()
    };
    // The canonical copy of a call result can carry a word bound even
    // when the raw return register has none. Both paths must respect 256.
    for copy_input in [false, true] {
        let input = u32::from(copy_input);
        assert_eq!(
            run_graph(copy_input, selected_input_range(input, 256)),
            required
        );
        assert_eq!(
            run_graph(copy_input, selected_input_range(input, 255)),
            [Kind::BitwiseNotI64]
        );
    }
    // A bound only on the extension's result says nothing about its input.
    assert_eq!(run_graph(false, selected_input_range(1, 255)), required);
}

#[test]
fn selected_value_ranges_seed_aegraph_and_without_selected_drops_them() {
    use SelectedInstructionKind as Kind;
    let (mut function, environment, keys, class) =
        extend_byte_then_invert(NativeTarget::linux_x64(), false);
    let selected_ranges = selected_input_range(0, 200);
    let entry_ranges = crate::aegraph::EntryRanges::with_selected(&selected_ranges);
    assert!(entry_ranges.without_selected().is_none());
    let changed = optimize_function_aegraph(
        &mut function,
        &environment,
        &keys,
        class,
        Some(entry_ranges),
    );
    assert!(
        changed,
        "SelectedValueRanges should enable ZeroExtendU8 elision"
    );
    selected_instructions::verify_selected_function_invariants(&function).unwrap();
    assert!(
        matches!(
            &function.blocks[0].instructions[..],
            [row] if row.kind == Kind::BitwiseNotI64
        ),
        "redundant ZeroExtendU8 must be elided using SelectedValueRanges: {:?}",
        function.blocks[0].instructions
    );
}

#[test]
fn bounded_search_consumes_current_ranges_and_invalidates_rewritten_registers() {
    use crate::selected_rewrites::structural_rewrites::checks;
    use optimization_core::{Optimization, OptimizationSelections};
    use selected_instructions::{SelectedInstructionKind as Kind, StagedOptimizedCustodyCore};

    let selections =
        OptimizationSelections::new([Optimization::SelectedBoundedExactExtraction]).unwrap();
    for target in [NativeTarget::linux_x64(), NativeTarget::linux_arm64()] {
        for (input, upper, redundant) in [(0, 255, true), (0, 256, false), (1, 255, false)] {
            let (program, environment) =
                byte_extension_program(target, false, selected_input_range(input, upper));
            let custody = StagedOptimizedCustodyCore {
                psi: program.plan.psi,
                target,
                entry: program.plan.entry,
                selection: optimization_core::OptimizationSelectionIdentity::from_bytes([3; 32]),
                budget_per_pass: optimization_core::OptimizationWorkBudget::new(1, 1, 1, 1, 1)
                    .unwrap(),
                optimization_unit: program.optimization_unit,
                work_schedule: program.work_schedule,
                register_environment: environment.identity(),
            };
            let run = checks::run_structural_rewrites(&program, custody, &environment, &selections)
                .unwrap()
                .unwrap();
            checks::validate_structural_rewrites(&run).unwrap();
            let output = run.output();
            let rewritten = output.function(output.entry).unwrap();
            selected_instructions::verify_selected_function_invariants(rewritten).unwrap();
            let kinds = rewritten.blocks[0]
                .instructions
                .iter()
                .map(|row| row.kind)
                .collect::<Vec<_>>();
            if redundant {
                assert_eq!(kinds, [Kind::BitwiseNotI64]);
                let preserved = output
                    .contracts
                    .selected_value_ranges(output.entry)
                    .expect("surviving entry parameter range must be preserved across aegraph");
                selected_instructions::verify_selected_function_value_ranges(rewritten, preserved)
                    .unwrap();
                assert_eq!(preserved, &selected_input_range(input, upper));
            } else {
                assert_eq!(kinds, [Kind::ZeroExtendU8, Kind::BitwiseNotI64]);
            }
        }
    }
}

fn neighboring_extensions(
    target: NativeTarget,
) -> (
    selected_instructions::SelectedProgram,
    ValidatedTargetRegisterEnvironment,
) {
    use std::sync::Arc;

    let (mut program, environment) =
        byte_extension_program(target, false, selected_input_range(0, 255));
    let plan = Arc::make_mut(&mut program.plan);
    let first = plan.functions[0].clone();
    let mut second = first.clone();
    let other = semantic_vocabulary::MachineId::new(9).unwrap();
    Arc::make_mut(&mut second.contracts).machine = other;
    plan.contracts = Arc::new(
        crate::machine_fixture::program_contracts(
            target,
            other,
            vec![first.machine, other],
            calling_conventions::CallingPolicy::native_for_target(target),
        )
        .with_selected_value_ranges(vec![
            (first.machine, Arc::new(selected_input_range(0, 255))),
            (other, Arc::new(selected_input_range(0, 256))),
        ]),
    );
    plan.entry = other;
    plan.functions = vec![first, second].into();
    (program, environment)
}

#[test]
fn baseline_rebuild_keeps_ranges_only_for_unchanged_functions() {
    use crate::selected_rewrites::structural_rewrites::checks;
    use optimization_core::{Optimization, OptimizationSelections};
    use selected_instructions::{SelectedInstructionKind as Kind, StagedOptimizedCustodyCore};

    let selections =
        OptimizationSelections::new([Optimization::SelectedBoundedExactExtraction]).unwrap();
    for target in [NativeTarget::linux_x64(), NativeTarget::linux_arm64()] {
        let (mut program, environment) = neighboring_extensions(target);
        let original = std::sync::Arc::clone(&program.plan);
        // Empty selection skips aegraph, so both functions remain unchanged and
        // keep their selected value ranges.
        crate::selected_rewrites::vector_promotion::normalize_baseline_addressing(
            &mut program,
            &environment,
            &OptimizationSelections::default(),
        )
        .unwrap();
        assert_eq!(
            program.plan.functions[0].blocks[0].instructions.len(),
            2,
            "baseline addressing must not run implicit aegraph"
        );
        assert_eq!(
            program
                .plan
                .contracts
                .selected_value_ranges(program.plan.functions[0].machine),
            Some(&selected_input_range(0, 255))
        );
        assert_eq!(
            program.plan.contracts.selected_value_ranges(original.entry),
            Some(&selected_input_range(0, 256))
        );

        // Explicit graph selection rewrites only function 0, keeping its
        // surviving entry parameter ranges intact alongside the unchanged entry.
        let custody = StagedOptimizedCustodyCore {
            psi: program.plan.psi,
            target,
            entry: program.plan.entry,
            selection: optimization_core::OptimizationSelectionIdentity::from_bytes([5; 32]),
            budget_per_pass: optimization_core::OptimizationWorkBudget::new(1, 1, 1, 1, 1).unwrap(),
            optimization_unit: program.optimization_unit,
            work_schedule: program.work_schedule,
            register_environment: environment.identity(),
        };
        let run = checks::run_structural_rewrites(&program, custody, &environment, &selections)
            .unwrap()
            .unwrap();
        let output = run.output();
        let rewritten = &output.functions[0];
        assert!(
            matches!(&rewritten.blocks[0].instructions[..], [row] if row.kind == Kind::BitwiseNotI64)
        );
        let preserved = output
            .contracts
            .selected_value_ranges(rewritten.machine)
            .expect("rewritten function keeps valid surviving entry parameter ranges");
        selected_instructions::verify_selected_function_value_ranges(rewritten, preserved).unwrap();
        assert_eq!(preserved, &selected_input_range(0, 255));
        assert_eq!(
            output.function(original.entry),
            original.function(original.entry)
        );
        assert_eq!(
            output.contracts.selected_value_ranges(original.entry),
            Some(&selected_input_range(0, 256))
        );
    }
}

#[test]
fn removing_a_body_preserves_shifted_ranges_without_restoring_obsolete_facts() {
    let (program, _) = neighboring_extensions(NativeTarget::linux_x64());
    let first = program.plan.functions[0].clone();
    let second = program.plan.functions[1].clone();
    let shortened = crate::rewritten_plan_with_call_rewrites(
        &program.plan,
        vec![second.clone()],
        Vec::new(),
        Vec::new(),
    )
    .unwrap();
    assert_eq!(
        shortened.contracts.selected_value_ranges(second.machine),
        Some(&selected_input_range(0, 256))
    );
    assert!(
        shortened
            .contracts
            .selected_value_ranges(first.machine)
            .is_none()
    );
    let restored = crate::rewritten_plan_with_call_rewrites(
        &shortened,
        vec![first, second],
        Vec::new(),
        Vec::new(),
    )
    .unwrap();
    assert_eq!(restored.contracts, shortened.contracts);
}

#[test]
fn packed_promotion_tracks_entry_words_across_dead_register_compaction() {
    use selected_instructions::SelectedInstructionKind as Kind;
    use std::sync::Arc;

    for target in [NativeTarget::linux_x64(), NativeTarget::linux_arm64()] {
        for (register, upper, redundant) in [(1, 255, true), (1, 256, false), (0, 255, false)] {
            let (mut program, environment) =
                byte_extension_program(target, true, selected_input_range(register, upper));
            let plan = Arc::make_mut(&mut program.plan);
            let function = &mut plan.functions[0];
            // Both extensions read entry word 1. The unused byte in 0 is
            // always bounded by 255. Pruning it gives its ID to the input.
            function.virtual_registers.swap(0, 1);
            function.virtual_registers[0].id = VirtualRegisterId(0);
            function.virtual_registers[1].id = VirtualRegisterId(1);
            let rows = &mut function.blocks[0].instructions;
            let mut dead = rows[1].clone();
            dead.id = rows[0].id;
            dead.operands[1].virtual_register = VirtualRegisterId(0);
            rows[0] = dead;
            selected_instructions::verify_selected_function_invariants(function).unwrap();
            crate::selected_rewrites::vector_promotion::promote_and_simplify_functions(
                std::slice::from_mut(function),
                &environment,
                crate::selected_rewrites::vector_promotion::PromoteAndSimplifyOptions {
                    contracts: Some(&plan.contracts),
                    ..Default::default()
                },
            )
            .unwrap();
            selected_instructions::verify_selected_function_invariants(function).unwrap();
            assert!(matches!(
                function.virtual_registers[0].origin,
                selected_instructions::VirtualRegisterOrigin::EntryParameter { .. }
            ));
            let kinds = function.blocks[0]
                .instructions
                .iter()
                .map(|row| row.kind)
                .collect::<Vec<_>>();
            if redundant {
                assert_eq!(kinds, [Kind::BitwiseNotI64]);
            } else {
                assert_eq!(kinds, [Kind::ZeroExtendU8, Kind::BitwiseNotI64]);
            }
        }
    }
}

#[test]
fn entry_remap_rejects_a_different_source_and_drops_block_refinements() {
    use selected_instructions::{SelectedBlockId, VirtualRegisterOrigin};
    use std::sync::Arc;

    let (mut function, _, _, _) = extend_byte_then_invert(NativeTarget::linux_x64(), false);
    let original = Arc::clone(&function.contracts);
    let mut selected = selected_input_range(0, 256);
    selected.block_offsets = Arc::from([0, 1]);
    selected.block_entries = selected_input_range(0, 255).register_ranges;
    let entry = EntryRanges::with_selected(&selected);
    let remapped = entry.remap_parameters(&original, &function).unwrap();
    assert_eq!(
        remapped.range_at_block(VirtualRegisterId(0), SelectedBlockId(0)),
        selected.register_range(VirtualRegisterId(0))
    );

    function.virtual_registers[0].origin = VirtualRegisterOrigin::EntryParameter {
        parameter_index: 0,
        source_value: semantic_vocabulary::ValueId::new(900).unwrap(),
    };
    assert!(entry.remap_parameters(&original, &function).is_none());
}

#[test]
fn graph_uses_the_guard_only_in_its_own_successor() {
    use crate::selected_rewrites::structural_rewrites::instruction_from_row;
    use selected_instructions::{
        SelectedBlock, SelectedBlockId, SelectedBlockOrigin, SelectedInstructionKind as Kind,
        SelectedSuccessor, SelectedSuccessorRole, SelectedTerminator,
    };
    use semantic_vocabulary::{BlockId, EdgeId};

    for target in [NativeTarget::linux_x64(), NativeTarget::linux_arm64()] {
        let (mut function, environment, keys, class) =
            tests::build_single_block_fn(target, 1, 4, vec![], VirtualRegisterId(2));
        let rows = EmitRows::resolve(&environment, &keys, target.architecture).unwrap();
        let instruction = |index, kind, key, operands: &[VirtualRegisterId]| {
            instruction_from_row(
                SelectedInstructionId(index),
                kind,
                operands,
                SelectedInstructionProvenance::default(),
                environment.constraint(key).unwrap(),
            )
            .unwrap()
        };
        let edge = |number: u32| EdgeId::new(u64::from(number)).unwrap();
        let source = |index: u32| BlockId::new(u64::from(index) + 1).unwrap();
        let successor = |index| SelectedSuccessor {
            role: SelectedSuccessorRole::Semantic,
            psi_edge: Some(edge(index)),
            block: SelectedBlockId(index),
            source_target: source(index),
            bindings: vec![],
            structural_bindings: vec![],
            structural_case: None,
            work: vec![],
        };
        let guard = SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(source(0)),
            instructions: vec![instruction(
                0,
                Kind::CompareI64Immediate {
                    immediate: selected_instructions::SelectedInt64Immediate::unsigned(256),
                },
                keys.compare_i64_immediate,
                &[VirtualRegisterId(0)],
            )],
            terminator: SelectedTerminator::ConditionalBranchU64LessThan {
                instruction: instruction(
                    1,
                    Kind::ConditionalBranchU64LessThan,
                    keys.conditional_branch,
                    &[],
                ),
                when_less: successor(1),
                when_not_less: successor(2),
            },
        };
        let mut arm = |index: u32| {
            let start = 2 + (index - 1) * 3;
            let first = 1 + (index - 1) * 2;
            let mut instructions = Vec::new();
            for (offset, node) in [
                (0, ENode::Zext(EClassId(0), 8)),
                (1, ENode::Not(EClassId(first))),
            ] {
                let destination = VirtualRegisterId(first + offset);
                let id = SelectedInstructionId(start + offset);
                function.virtual_registers[destination.0 as usize].origin =
                    VirtualRegisterOrigin::InstructionScratch {
                        instruction: id,
                        operand: 0,
                    };
                instructions.push(
                    rows.build_instruction(
                        node,
                        destination,
                        id,
                        SelectedInstructionProvenance::default(),
                        |child| Some(VirtualRegisterId(child.0)),
                    )
                    .unwrap(),
                );
            }
            SelectedBlock {
                id: SelectedBlockId(index),
                origin: SelectedBlockOrigin::Source(source(index)),
                instructions,
                terminator: SelectedTerminator::Return {
                    instruction: instruction(
                        start + 2,
                        Kind::ReturnScalar,
                        keys.return_i64,
                        &[VirtualRegisterId(first + 1)],
                    ),
                    psi_return_edge: edge(index + 2),
                },
            }
        };
        function.blocks = vec![guard, arm(1), arm(2)].into();
        function.provenance.edges = (1..=4).map(edge).collect();
        let mut ranges = selected_input_range(0, 256);
        ranges.block_offsets = [0, 0, 1, 1].into();
        ranges.block_entries = selected_input_range(0, 255).register_ranges;
        selected_instructions::verify_selected_function_invariants(&function).unwrap();
        selected_instructions::verify_selected_function_value_ranges(&function, &ranges).unwrap();
        optimize_function_aegraph(
            &mut function,
            &environment,
            &keys,
            class,
            Some(EntryRanges::with_selected(&ranges)),
        );
        selected_instructions::verify_selected_function_invariants(&function).unwrap();
        let kinds = |index: usize| {
            function.blocks[index]
                .instructions
                .iter()
                .map(|row| row.kind)
                .collect::<Vec<_>>()
        };
        assert_eq!(kinds(1), [Kind::BitwiseNotI64]);
        assert_eq!(kinds(2), [Kind::ZeroExtendU8, Kind::BitwiseNotI64]);
    }
}

#[test]
fn inlined_exact_add_preserves_inlined_machine_and_call_chain_across_aegraph_rewrite() {
    let mut facts = selected_instructions::SelectedPayloads::default();
    use selected_instructions::{InlinedCalleeRecord, SelectedInstructionKind as Kind};
    use semantic_vocabulary::{MachineId, ObligationId, OperationId};

    let target = NativeTarget::linux_arm64();
    let environment = baseline_target_register_environment(target).unwrap();
    let keys = environment.selected_keys();
    let rows = EmitRows::resolve(&environment, &keys, target.architecture).unwrap();

    let caller_machine = MachineId::new(1).expect("caller machine");
    let callee_machine = MachineId::new(7).expect("callee machine");
    let call_record = InlinedCalleeRecord {
        caller: caller_machine,
        callee: callee_machine,
        call_operation: OperationId::new(3).expect("call operation"),
    };
    let obligation = ObligationId::new(6).expect("obligation");
    let accepted_fact = facts
        .exact_facts
        .push(optimization_core::AcceptedObligationFactIdentity::from_bytes([0x66; 32]));

    let literal = rows
        .build_instruction(
            ENode::Const(5),
            VirtualRegisterId(1),
            SelectedInstructionId(0),
            SelectedInstructionProvenance::default(),
            |_| None,
        )
        .unwrap();
    let mut inlined_provenance = SelectedInstructionProvenance::default();
    inlined_provenance.set_inlined_machine(callee_machine);
    inlined_provenance.set_inlined_call_chain(vec![call_record]);
    let mut exact_add = rows
        .build_instruction(
            ENode::Add(EClassId(0), EClassId(1)),
            VirtualRegisterId(2),
            SelectedInstructionId(1),
            inlined_provenance,
            |child| Some(VirtualRegisterId(child.0)),
        )
        .unwrap();
    exact_add.kind = Kind::ExactAddI64 {
        obligation,
        accepted_fact,
    };
    let live_out = rows
        .build_instruction(
            ENode::Not(EClassId(2)),
            VirtualRegisterId(3),
            SelectedInstructionId(2),
            SelectedInstructionProvenance::default(),
            |child| Some(VirtualRegisterId(child.0)),
        )
        .unwrap();

    let (mut function, environment, keys, class) = tests::build_single_block_fn(
        target,
        1,
        3,
        vec![literal, exact_add, live_out],
        VirtualRegisterId(3),
    );
    function.payloads = facts;
    optimize_function_aegraph(&mut function, &environment, &keys, class, None);
    selected_instructions::verify_selected_function_invariants(&function).unwrap();

    let exact_instruction = function.blocks[0]
        .instructions
        .iter()
        .find(|instruction| {
            matches!(
                instruction.kind,
                Kind::ExactAddI64 {
                    obligation: found_obligation,
                    accepted_fact: found_fact,
                } | Kind::ExactAddI64Immediate {
                    obligation: found_obligation,
                    accepted_fact: found_fact,
                    ..
                } if found_obligation == obligation && found_fact == accepted_fact
            )
        })
        .expect("expected exact add instruction to survive aegraph rewrite");
    assert_eq!(
        exact_instruction.provenance.inlined_machine(),
        Some(callee_machine),
        "aegraph rewrite dropped inlined_machine on transported exact add"
    );
    assert_eq!(
        exact_instruction.provenance.inlined_call_chain(),
        &[call_record],
        "aegraph rewrite dropped inlined_call_chain on transported exact add"
    );
}
