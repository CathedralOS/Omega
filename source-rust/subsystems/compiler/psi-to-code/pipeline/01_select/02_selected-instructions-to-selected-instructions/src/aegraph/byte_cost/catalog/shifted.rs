// Exhaustively verify shifted-register products and shifted binary ALU encodings from independent machine-word templates without depending on the selector or encoder.

use super::*;
use selected_instructions::{
    MachineCallEffect, MachineCleanupEffect, MachineEncodedEffects, MachineTrapBehavior,
};

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct Witness {
    bytes: [u8; 4],
    price: Option<u32>,
}

fn expected_word(word: u32) -> Witness {
    Witness {
        bytes: word.to_le_bytes(),
        price: Some(4),
    }
}

// x0 (rax) is the base. The index is x0 for a product, x1 (rcx) for
// two independent inputs. Always use x2 (rdx) for the distinct result.
fn expected_add(architecture: Architecture, shift: u32, index: u32) -> Option<Witness> {
    match architecture {
        Architecture::Aarch64 => Some(expected_word(0x8b00_0002 | index << 16 | shift << 10)),
        Architecture::X86_64 if shift <= 3 => Some(Witness {
            bytes: [0x48, 0x8d, 0x14, ((shift << 6) | (index << 3)) as u8],
            price: Some(4),
        }),
        Architecture::X86_64
        | Architecture::Alpha
        | Architecture::Riscv64
        | Architecture::Wasm32
        | Architecture::Wasm64 => None,
    }
}

fn product_catalog(architecture: Architecture, coefficient: u64) -> Vec<Witness> {
    // Enumerate legal words, then evaluate their coefficient. Do not
    // factor the source literal as the production matcher does.
    let mut expected = Vec::new();
    for shift in 1..64 {
        let scale = 1u64 << shift;
        if 1 + scale == coefficient
            && let Some(add) = expected_add(architecture, shift, 0)
        {
            expected.push(add);
        }
        if architecture == Architecture::Aarch64 && 1u64.wrapping_sub(scale) == coefficient {
            expected.push(expected_word(0xcb00_0002 | shift << 10));
        }
    }
    expected
}

fn compare(mut expected: Vec<Witness>, mut actual: Vec<Witness>) -> Result<(), String> {
    expected.sort_unstable();
    actual.sort_unstable();
    if expected == actual {
        Ok(())
    } else {
        Err(format!("expected {expected:?}, observed {actual:?}"))
    }
}

fn observed(
    target: NativeTarget,
    rows: &EmitRows<'_>,
    graph: &mut AeGraph,
    root: EClassId,
) -> Vec<Witness> {
    rewrites::saturate(graph, rows.rewrite_caps(&[], None), MAX_SATURATION_ITERS);
    let environment = baseline_target_register_environment(target).unwrap();
    let physical = environment.physical();
    let prepared = prepared_machine_effect_catalog(target, environment.constraints()).unwrap();
    let mut witnesses = Vec::new();
    for &node_id in graph.class_nodes(graph.find_const(root)) {
        let node = graph.node(node_id);
        if !matches!(
            node,
            ENode::AddShiftedLeft { .. } | ENode::ShiftedAlu { .. }
        ) {
            continue;
        }
        assert!(rows.can_emit_node(node, &[]));
        let row = rows
            .build_instruction(
                node,
                VirtualRegisterId(2),
                SelectedInstructionId(0),
                SelectedInstructionProvenance::default(),
                |class| {
                    graph
                        .class_nodes(graph.find_const(class))
                        .iter()
                        .find_map(|&child| {
                            if let ENode::External(input) = graph.node(child) {
                                Some(input)
                            } else {
                                None
                            }
                        })
                },
            )
            .unwrap();
        let declaration = prepared
            .catalog()
            .declaration_by_semantic(machine_semantic_kind(row.kind))
            .unwrap();
        assert_eq!(row.constraint, declaration.constraint);
        assert_eq!(declaration.memory, MachineMemoryEffect::NoneV1);
        assert_eq!(declaration.barrier, MachineBarrier::None);
        assert_eq!(declaration.trap, MachineTrapBehavior::NeverV1);
        assert_eq!(declaration.call, MachineCallEffect::NoneV1);
        assert_eq!(declaration.cleanup, MachineCleanupEffect::NoneV1);
        let registers = if target.architecture == Architecture::Aarch64 {
            ["x0", "x1", "x2"]
        } else {
            ["rax", "rcx", "rdx"]
        }
        .map(|name| physical.model().view_named(name).unwrap().id);
        let views = row
            .operands
            .iter()
            .map(|operand| registers[operand.virtual_register.0 as usize])
            .collect::<Vec<_>>();
        let [alternative] = &declaration.alternatives[..] else {
            panic!("expected exactly one baseline shifted register form");
        };
        assert_eq!(
            alternative.applicability,
            MachineAlternativeApplicability::Always
        );
        assert_eq!(
            alternative.encoded,
            MachineEncodedEffects::fallthrough_v1(vec![0, 1], vec![2])
        );
        let bytes = if target.architecture == Architecture::Aarch64 {
            let encoding = isa_aarch64::encode_aarch64_selected_form(
                physical,
                row.kind,
                alternative.key,
                &views,
            )
            .unwrap();
            let footprint = encoding.footprint();
            assert_eq!(footprint.encoded, alternative.encoded);
            assert!(!footprint.writes_nzcv);
            assert_eq!(footprint.register_reads, views[..2]);
            assert_eq!(footprint.register_writes, views[2..]);
            encoding.bytes().try_into().unwrap()
        } else {
            let encoding = isa_x86_64::encode_x86_64_selected_form(
                physical,
                row.kind,
                alternative.key,
                &views,
            )
            .unwrap();
            let footprint = encoding.footprint();
            assert_eq!(footprint.encoded, alternative.encoded);
            assert!(!footprint.writes_rflags);
            encoding.bytes().try_into().unwrap()
        };
        witnesses.push(Witness {
            bytes,
            price: node_bytes(graph, rows, node),
        });
    }
    witnesses
}

#[test]
fn shifted_register_products_cover_both_coefficients_and_all_scales() {
    let mut coefficients = vec![0, 1, 7, 10, 0x7fff_ffff_ffff_ffff, u64::MAX - 1];
    for shift in 1..64 {
        coefficients.extend([1 + (1u64 << shift), 1u64.wrapping_sub(1u64 << shift)]);
    }
    coefficients.sort_unstable();
    coefficients.dedup();
    for (name, target) in hosted_targets() {
        let environment = baseline_target_register_environment(target).unwrap();
        let keys = environment.selected_keys();
        let rows = EmitRows::resolve(&environment, &keys, target.architecture).unwrap();
        let mut forms = 0;
        for &coefficient in &coefficients {
            let mut graph = AeGraph::with_capacity(8);
            let input = graph.add(ENode::External(VirtualRegisterId(0)));
            let literal = graph.add(ENode::Const(coefficient));
            let root = graph.add(ENode::Mul(input, literal));
            let actual = observed(target, &rows, &mut graph, root);
            forms += actual.len();
            compare(product_catalog(target.architecture, coefficient), actual)
                .unwrap_or_else(|error| panic!("{name} coefficient={coefficient}: {error}"));
        }
        println!(
            "catalog {name} products={} shifted_forms={forms}",
            coefficients.len()
        );
    }
}

#[test]
fn shifted_binary_operations_cover_every_nonzero_shift() {
    type Binary = fn(EClassId, EClassId) -> ENode;
    let operations: [(Binary, u32); 5] = [
        (ENode::Add, 0x8b01_0002),
        (ENode::Sub, 0xcb01_0002),
        (ENode::And, 0x8a01_0002),
        (ENode::Or, 0xaa01_0002),
        (ENode::Xor, 0xca01_0002),
    ];
    let shifts: [fn(EClassId, u8) -> ENode; 3] = [ENode::ShlImm, ENode::ShrUImm, ENode::ShrSImm];
    for (name, target) in hosted_targets() {
        let environment = baseline_target_register_environment(target).unwrap();
        let keys = environment.selected_keys();
        let rows = EmitRows::resolve(&environment, &keys, target.architecture).unwrap();
        let mut cases = 0;
        let mut forms = 0;
        for (operation, template) in operations {
            for (direction, shifted) in shifts.into_iter().enumerate() {
                for shift in 1..64 {
                    let mut graph = AeGraph::with_capacity(8);
                    let base = graph.add(ENode::External(VirtualRegisterId(0)));
                    let index = graph.add(ENode::External(VirtualRegisterId(1)));
                    let operand = graph.add(shifted(index, shift as u8));
                    let root = graph.add(operation(base, operand));
                    let expected = if direction == 0 && template == 0x8b01_0002 {
                        expected_add(target.architecture, shift, 1)
                    } else {
                        (target.architecture == Architecture::Aarch64).then(|| {
                            expected_word(template | (direction as u32) << 22 | shift << 10)
                        })
                    };
                    let actual = observed(target, &rows, &mut graph, root);
                    cases += 1;
                    forms += actual.len();
                    compare(expected.into_iter().collect(), actual).unwrap_or_else(|error| {
                        panic!("{name} {template:#x} direction={direction} shift={shift}: {error}")
                    });
                }
            }
        }
        println!("catalog {name} binary={cases} shifted_forms={forms}");
    }
}

#[test]
fn reject_omissions_same_length_mutations_and_wrong_prices() {
    let target = NativeTarget::linux_arm64();
    let environment = baseline_target_register_environment(target).unwrap();
    let keys = environment.selected_keys();
    let rows = EmitRows::resolve(&environment, &keys, target.architecture).unwrap();
    let coefficient = 1 + (1u64 << 63);
    let mut graph = AeGraph::with_capacity(8);
    let input = graph.add(ENode::External(VirtualRegisterId(0)));
    let literal = graph.add(ENode::Const(coefficient));
    let root = graph.add(ENode::Mul(input, literal));
    let actual = observed(target, &rows, &mut graph, root);
    let verify = |words| compare(product_catalog(target.architecture, coefficient), words);
    verify(actual.clone()).unwrap();
    // Both ADD and SUB are legal for this coefficient. Dropping even a
    // tied alternative leaves the optimum intact, but breaks the catalog.
    assert_eq!(actual.len(), 2);
    assert!(verify(actual[1..].to_vec()).is_err());
    for bit in 0..32 {
        let mut altered = actual.clone();
        altered[0].bytes[bit / 8] ^= 1 << (bit % 8);
        assert!(verify(altered).is_err(), "changed bit {bit}");
    }
    let mut altered = actual;
    altered[0].price = Some(3);
    assert!(verify(altered).is_err());
}
