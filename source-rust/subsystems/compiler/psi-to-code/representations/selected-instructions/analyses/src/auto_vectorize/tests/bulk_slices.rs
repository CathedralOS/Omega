use super::*;
use selected_instructions::SelectedInstructionKind as Kind;

fn fill_loop(
    target: NativeTarget,
    width: u8,
    literal: Option<u64>,
) -> (
    SelectedFunction,
    LegalizedStructuralContract,
    SelectedConstraintKeys,
    PreparedRegisterConstraintCatalog,
) {
    let (mut function, structural, keys, catalog) =
        build_loop_fixture(target, TestLoopKind::I32Copy);
    let body = &mut function.blocks[1].instructions;
    let increment = body.pop().unwrap();
    let store = body.pop().unwrap();
    body.clear();
    let value = if let Some(bits) = literal {
        let result = VirtualRegisterId(5);
        body.push(
            build_inst(
                SelectedInstructionId(3),
                Kind::MaterializeI64 {
                    value: selected_instructions::SelectedInt64Immediate::unsigned(bits),
                },
                keys.materialize_i64,
                &[result],
                &catalog,
                store.provenance.clone(),
            )
            .unwrap(),
        );
        result
    } else {
        VirtualRegisterId(3)
    };
    body.push(
        build_inst(
            store.id,
            Kind::StoreIndexed {
                byte_offset: 0,
                byte_size: width,
                scale: width,
            },
            keys.store_indexed.unwrap(),
            &[VirtualRegisterId(0), VirtualRegisterId(4), value],
            &catalog,
            store.provenance,
        )
        .unwrap(),
    );
    body.push(increment);
    let accesses = &mut Arc::make_mut(&mut function.contracts).memory_accesses;
    accesses.retain(|access| access.instruction == store.id);
    accesses[0].byte_count = u32::from(width);
    (function, structural, keys, catalog)
}

fn select(
    function: &mut SelectedFunction,
    structural: &LegalizedStructuralContract,
    keys: &SelectedConstraintKeys,
    catalog: &PreparedRegisterConstraintCatalog,
) {
    vectorize_scalar_loops_with_policy(
        function,
        Some(structural),
        true,
        true,
        catalog.architecture() == target::Architecture::Aarch64,
        keys,
        catalog,
    )
    .unwrap();
}

#[test]
fn fill_broadcasts_once_and_keeps_the_scalar_tail() {
    for target in [NativeTarget::macos_arm64(), NativeTarget::linux_x64()] {
        for width in [1, 2, 4] {
            for value in [None, Some(0), Some(0x89ab_cdef)] {
                let (mut function, structural, keys, catalog) = fill_loop(target, width, value);
                select(&mut function, &structural, &keys, &catalog);
                verify_selected_function_invariants_with_scratch(
                    &function,
                    &mut SelectedInvariantScratch::new(),
                )
                .unwrap();
                assert_eq!(function.instructions().filter(|instruction| {
                    matches!(instruction.kind, Kind::PackedBroadcastGpr { lane_bytes, .. } if lane_bytes == width)
                }).count(), 1, "{target:?} width={width} value={value:?}");
                assert!(has_instruction(&function, |kind| matches!(
                    kind,
                    Kind::PackedStore128Indexed { .. }
                )));
                assert!(has_instruction(
                    &function,
                    |kind| matches!(kind, Kind::StoreIndexed { byte_size, .. } if byte_size == width)
                ));
                assert!(!has_instruction(&function, |kind| matches!(
                    kind,
                    Kind::PackedLoad128Indexed { .. }
                )));
            }
        }
    }
}

#[test]
fn fill_refuses_nonuniform_values_nonexclusive_storage_and_obligations() {
    for target in [NativeTarget::macos_arm64(), NativeTarget::linux_x64()] {
        for hazard in 0..5 {
            let (mut function, mut structural, keys, catalog) = fill_loop(target, 4, None);
            let body = &mut function.blocks[1].instructions;
            match hazard {
                0 => body[0].operands[2].virtual_register = VirtualRegisterId(4),
                1 => {
                    let mut params = structural.parameters.to_vec();
                    params[0].semantic.access = StructuralAccess::SharedBorrow;
                    structural.parameters = params.into();
                }
                2 => body[1].kind = Kind::WrappingAddI64Immediate { offset: 2 },
                3 => body[0].provenance.push_inlined_obligation(
                    MachineId::new(1).unwrap(),
                    semantic_vocabulary::ObligationId::new(1).unwrap(),
                ),
                4 => {
                    body[0].kind = Kind::StoreIndexed {
                        byte_offset: 0,
                        byte_size: 4,
                        scale: 2,
                    }
                }
                _ => unreachable!(),
            }
            let original = function.clone();
            select(&mut function, &structural, &keys, &catalog);
            assert_eq!(function, original, "{target:?} hazard={hazard}");
        }
    }
}
