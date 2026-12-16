/*
We provide the shared block-ordering test suite (`order_suite!`) and synthetic control-flow graph builders exercised against both the producer's block-order derivation (`ordinary::derive_order`) and the independent validator's reconstruction (`validation::derive_order`). Each implementation is checked directly against raw control-flow fixtures so the validator is never tested merely by agreeing with the producer.
*/

use register_model::{RegisterConstraintFamily, RegisterConstraintKey};
use selected_instructions::{
    SelectedBlock, SelectedBlockId, SelectedFunction, SelectedInstruction, SelectedInstructionId,
    SelectedInstructionKind, SelectedSuccessor, SelectedTerminator,
};
use semantic_vocabulary::{BlockId, EdgeId, MachineId};

use crate::{OptimizedResolvedSelectedFormLayoutError, SelectedFunctionLayoutPolicy};

pub(crate) fn projected_order(
    source: &SelectedFunction,
    policy: SelectedFunctionLayoutPolicy,
    derive: fn(
        &machine_code::layout_requirements::EncodedLayoutFunction,
        SelectedFunctionLayoutPolicy,
    ) -> Result<
        Vec<&machine_code::layout_requirements::EncodedLayoutBlock>,
        OptimizedResolvedSelectedFormLayoutError,
    >,
) -> Result<Vec<&SelectedBlock>, OptimizedResolvedSelectedFormLayoutError> {
    let current = encoding_admission::layout_requirements::prepare_function_control(source);
    let order = derive(&current, policy)?;
    Ok(order
        .iter()
        .map(|block| {
            source
                .blocks
                .iter()
                .find(|original| original.id == block.id)
                .unwrap()
        })
        .collect())
}

pub(crate) type Derive =
    for<'a> fn(
        &'a SelectedFunction,
        SelectedFunctionLayoutPolicy,
    ) -> Result<Vec<&'a SelectedBlock>, OptimizedResolvedSelectedFormLayoutError>;

pub(crate) fn instruction(block: u32, kind: SelectedInstructionKind) -> SelectedInstruction {
    SelectedInstruction {
        id: SelectedInstructionId(block),
        kind,
        constraint: RegisterConstraintKey {
            family: RegisterConstraintFamily::Instruction,
            variant: 0,
        },
        operands: Vec::new(),
        implicit_uses: Vec::new(),
        implicit_defs: Vec::new(),
        clobbers: Vec::new(),
        provenance: Default::default(),
    }
}

pub(crate) fn successor(target: u32) -> SelectedSuccessor {
    SelectedSuccessor {
        structural_case: None,
        role: selected_instructions::SelectedSuccessorRole::Semantic,
        structural_bindings: Vec::new(),
        psi_edge: EdgeId::new(u64::from(target) + 1),
        block: SelectedBlockId(target),
        source_target: BlockId::new(u64::from(target) + 1).unwrap(),
        bindings: Vec::new(),
        work: Vec::new(),
    }
}

fn jump(source: u32, destination: u32) -> SelectedTerminator {
    SelectedTerminator::Jump {
        instruction: instruction(source, SelectedInstructionKind::Jump),
        successor: successor(destination),
    }
}

pub(crate) fn branch(source: u32, taken: u32, otherwise: u32) -> SelectedTerminator {
    SelectedTerminator::ConditionalBranch {
        instruction: instruction(source, SelectedInstructionKind::ConditionalBranchNonZero),
        when_nonzero: successor(taken),
        when_zero: successor(otherwise),
    }
}

fn returned(source: u32) -> SelectedTerminator {
    SelectedTerminator::Return {
        instruction: instruction(source, SelectedInstructionKind::ReturnUnit),
        psi_return_edge: EdgeId::new(u64::from(source) + 1).unwrap(),
    }
}

pub(crate) fn block_with(
    id: u32,
    instructions: Vec<SelectedInstruction>,
    terminator: SelectedTerminator,
) -> SelectedBlock {
    SelectedBlock {
        id: SelectedBlockId(id),
        origin: selected_instructions::SelectedBlockOrigin::Source(
            BlockId::new(u64::from(id) + 1).unwrap(),
        ),
        instructions,
        terminator,
    }
}

pub(crate) fn function_from_blocks(blocks: Vec<SelectedBlock>) -> SelectedFunction {
    SelectedFunction {
        contracts: std::sync::Arc::new(selected_instructions::SelectedFunctionContracts {
            structural_block_parameters: Vec::new(),
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            provenance: Default::default(),
            structural: None,
            outgoing_arguments: Vec::new(),
            local_storage_slots: Vec::new(),
            calls: Vec::new(),
            normalized_foreign_calls: Vec::new(),
            memory_accesses: Vec::new(),
            boundary_settlements: Vec::new(),
            virtual_registers: Vec::new(),
        }),
        entry_block: SelectedBlockId(0),
        blocks: blocks.into(),
    }
}

fn function(terminators: Vec<SelectedTerminator>) -> SelectedFunction {
    function_from_blocks(
        terminators
            .into_iter()
            .enumerate()
            .map(|(position, terminator)| block_with(position as u32, Vec::new(), terminator))
            .collect(),
    )
}

fn order(derive: Derive, function: &SelectedFunction) -> Vec<u32> {
    derive(
        function,
        SelectedFunctionLayoutPolicy::PerFunctionCanonicalShapeV1,
    )
    .unwrap()
    .into_iter()
    .map(|block| block.id.0)
    .collect()
}

pub(crate) fn nonentry_branch_and_explicit_backedge_use_ordinary_fallthrough_order(derive: Derive) {
    let graph = function(vec![jump(0, 1), branch(1, 2, 3), jump(2, 1), returned(3)]);
    assert_eq!(order(derive, &graph), vec![0, 1, 3, 2]);
}

pub(crate) fn explicit_jump_cycles_do_not_impose_fallthrough_cycles(derive: Derive) {
    assert_eq!(
        order(derive, &function(vec![jump(0, 1), jump(1, 0)])),
        vec![0, 1]
    );
}

pub(crate) fn existing_diamond_order_is_preserved(derive: Derive) {
    let graph = function(vec![branch(0, 1, 2), jump(1, 3), jump(2, 3), returned(3)]);
    assert_eq!(order(derive, &graph), vec![0, 2, 1, 3]);
}

pub(crate) fn conflicting_or_cyclic_fallthrough_is_not_silently_reordered(derive: Derive) {
    for graph in [
        function(vec![branch(0, 1, 2), branch(1, 0, 2), returned(2)]),
        function(vec![jump(0, 1), branch(1, 0, 2), branch(2, 0, 1)]),
    ] {
        assert!(
            derive(
                &graph,
                SelectedFunctionLayoutPolicy::PerFunctionCanonicalShapeV1
            )
            .is_err()
        );
    }
}

pub(crate) fn sparse_unsorted_identities_preserve_storage_order_and_fallthrough(derive: Derive) {
    let mut graph = function(vec![branch(0, 1, 2), returned(1), returned(2)]);
    graph.entry_block = SelectedBlockId(100);
    graph.blocks[0].id = SelectedBlockId(100);
    graph.blocks[1].id = SelectedBlockId(u32::MAX);
    graph.blocks[2].id = SelectedBlockId(7);
    graph.blocks[0].terminator = branch(0, u32::MAX, 7);
    assert_eq!(order(derive, &graph), vec![100, 7, u32::MAX]);
}

pub(crate) fn malformed_block_rosters_reject(derive: Derive) {
    let mut duplicate = function(vec![returned(0), returned(1)]);
    duplicate.blocks[1].id = duplicate.blocks[0].id;
    let mut missing_entry = function(vec![returned(0)]);
    missing_entry.entry_block = SelectedBlockId(9);
    for graph in [
        function(Vec::new()),
        duplicate,
        missing_entry,
        function(vec![branch(0, 1, 9), returned(1)]),
        function(vec![branch(0, 1, 0), returned(1)]),
        function(vec![returned(0), branch(1, 0, 0)]),
    ] {
        assert!(
            derive(
                &graph,
                SelectedFunctionLayoutPolicy::PerFunctionCanonicalShapeV1
            )
            .is_err()
        );
    }
}

pub(crate) fn many_disconnected_roots_and_reverse_fallthrough_chains_keep_canonical_order(
    derive: Derive,
) {
    let count = 4096;
    let graph = function((0..count).map(returned).collect());
    assert_eq!(order(derive, &graph), (0..count).collect::<Vec<_>>());

    let mut graph = function(
        (0..count)
            .map(|source| {
                if source <= 1 {
                    returned(source)
                } else {
                    branch(source, 0, source - 1)
                }
            })
            .collect(),
    );
    graph.entry_block = SelectedBlockId(count - 1);
    let expected: Vec<_> = (1..count).rev().chain(std::iter::once(0)).collect();
    assert_eq!(order(derive, &graph), expected);
}

pub(crate) fn unconditional_jumps_chain_fallthrough_across_single_and_multi_pred_targets(
    derive: Derive,
) {
    assert_eq!(
        order(
            derive,
            &function(vec![jump(0, 2), returned(1), jump(2, 3), returned(3)])
        ),
        vec![0, 2, 3, 1]
    );
    assert_eq!(
        order(
            derive,
            &function(vec![branch(0, 2, 3), returned(1), jump(2, 1), jump(3, 1)])
        ),
        vec![0, 3, 2, 1]
    );
    assert_eq!(
        order(derive, &function(vec![jump(0, 1), jump(1, 2), jump(2, 1)])),
        vec![0, 1, 2]
    );
}

macro_rules! order_suite {
    ($derive:path) => {
        #[test]
        fn nonentry_branch_and_explicit_backedge_use_ordinary_fallthrough_order() {
            crate::order_suite::nonentry_branch_and_explicit_backedge_use_ordinary_fallthrough_order(
                $derive,
            );
        }
        #[test]
        fn explicit_jump_cycles_do_not_impose_fallthrough_cycles() {
            crate::order_suite::explicit_jump_cycles_do_not_impose_fallthrough_cycles($derive);
        }
        #[test]
        fn existing_diamond_order_is_preserved() {
            crate::order_suite::existing_diamond_order_is_preserved($derive);
        }
        #[test]
        fn conflicting_or_cyclic_fallthrough_is_not_silently_reordered() {
            crate::order_suite::conflicting_or_cyclic_fallthrough_is_not_silently_reordered(
                $derive,
            );
        }
        #[test]
        fn sparse_unsorted_identities_preserve_storage_order_and_fallthrough() {
            crate::order_suite::sparse_unsorted_identities_preserve_storage_order_and_fallthrough(
                $derive,
            );
        }
        #[test]
        fn malformed_block_rosters_reject() {
            crate::order_suite::malformed_block_rosters_reject($derive);
        }
        #[test]
        fn many_disconnected_roots_and_reverse_fallthrough_chains_keep_canonical_order() {
            crate::order_suite::many_disconnected_roots_and_reverse_fallthrough_chains_keep_canonical_order(
                $derive,
            );
        }
        #[test]
        fn unconditional_jumps_chain_fallthrough_across_single_and_multi_pred_targets() {
            crate::order_suite::unconditional_jumps_chain_fallthrough_across_single_and_multi_pred_targets(
                $derive,
            );
        }
    };
}

pub(crate) use order_suite;
