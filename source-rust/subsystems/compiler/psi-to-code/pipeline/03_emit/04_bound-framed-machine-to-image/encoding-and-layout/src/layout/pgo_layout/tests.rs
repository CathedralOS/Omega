// Unit tests for PGO profile parsing, static/empirical hot-cold block layout, branch flipping, and soundness invariants in `pgo_layout`.

use super::branch_flip::{invert_control_alternatives, invert_predicate};
use super::{
    FunctionBranchWeights, PgoProfile, PgoProfileExt, reorder_function_fragment,
    replay_reordered_source,
};
use crate::frame_application::patch_branches;
use crate::relative_branches::validate_branch_row;
use machine_code::{
    BranchDisplacementField, EncodedBranchAlternative, EncodedControlAlternatives,
    EncodedControlIndex, FunctionAppliedFrameEpilogue, FunctionFragment, FunctionFragmentBlockSpan,
    FunctionFragmentControlProvenance, FunctionFragmentInstructionSpan, ResolvedBranchEvidence,
    ResolvedConditionalBranchEvidence, ResolvedConditionalBranchPredicate, ResolvedJumpEvidence,
    SelectedFormDecodedFootprint, SelectedFormEncodingRow, SelectedFormEncodingState,
    SelectedFormMachineDisposition,
};
use selected_instructions::{
    MachineAlternativeFamily, MachineAlternativeKey, MachineEncodedEffects, SelectedBlockId,
    SelectedCallTarget, SelectedInstructionId, SelectedInstructionProvenance,
};
use semantic_vocabulary::{EdgeId, MachineId, OperationId};
use std::sync::Arc;
use target::Architecture;
use target_vocabulary::{CallSiteOwner, TerminalPsiProvenance};

fn machine(id: u64) -> MachineId {
    MachineId::new(id).unwrap()
}

fn edge(id: u64) -> EdgeId {
    EdgeId::new(id).unwrap()
}

fn op(id: u64) -> OperationId {
    OperationId::new(id).unwrap()
}

fn empty_provenance() -> SelectedInstructionProvenance {
    SelectedInstructionProvenance::default()
}

fn empty_effects() -> MachineEncodedEffects {
    MachineEncodedEffects::fallthrough_v1(Vec::new(), Vec::new())
}

fn empty_footprint() -> SelectedFormDecodedFootprint {
    SelectedFormDecodedFootprint {
        register_reads: Vec::new(),
        register_writes: Vec::new(),
        implicit_defs: Vec::new(),
        implicit_clobbers: Vec::new(),
        encoded: empty_effects(),
    }
}

fn aarch64_nop_row(id: u32, offset: u64) -> FunctionFragmentInstructionSpan {
    FunctionFragmentInstructionSpan {
        instruction: SelectedInstructionId(id),
        alternative: MachineAlternativeKey {
            family: MachineAlternativeFamily::Load64,
            variant: 0,
        },
        offset,
        bytes: (0xd503_201f_u32.to_le_bytes().to_vec()).into(),
        branch: None,
        internal_machine_fixup: None,
        normalized_foreign_call_fixup: None,
        image_address_fixup: None,
        provenance: empty_provenance(),
        control: FunctionFragmentControlProvenance::None,
    }
}

fn aarch64_ret_row(id: u32, offset: u64, ret_edge: u64) -> FunctionFragmentInstructionSpan {
    FunctionFragmentInstructionSpan {
        instruction: SelectedInstructionId(id),
        alternative: MachineAlternativeKey {
            family: MachineAlternativeFamily::Load64,
            variant: 0,
        },
        offset,
        bytes: (0xd65f_03c0_u32.to_le_bytes().to_vec()).into(),
        branch: None,
        internal_machine_fixup: None,
        normalized_foreign_call_fixup: None,
        image_address_fixup: None,
        provenance: empty_provenance(),
        control: FunctionFragmentControlProvenance::Return {
            psi_return_edge: edge(ret_edge),
        },
    }
}

fn aarch64_trap_row(id: u32, offset: u64) -> FunctionFragmentInstructionSpan {
    FunctionFragmentInstructionSpan {
        instruction: SelectedInstructionId(id),
        alternative: MachineAlternativeKey {
            family: MachineAlternativeFamily::Load64,
            variant: 0,
        },
        offset,
        bytes: 0xd420_0020_u32.to_le_bytes().into(), // brk #1
        branch: None,
        internal_machine_fixup: None,
        normalized_foreign_call_fixup: None,
        image_address_fixup: None,
        provenance: empty_provenance(),
        control: FunctionFragmentControlProvenance::OperationTrap { operation: op(1) },
    }
}

fn make_control_index(
    entries: Vec<(SelectedInstructionId, EncodedControlAlternatives)>,
) -> EncodedControlIndex {
    let rows: Vec<SelectedFormEncodingRow> = entries
        .into_iter()
        .map(|(instruction, alternatives)| SelectedFormEncodingRow {
            instruction,
            alternative: alternatives.baseline.alternative,
            machine_disposition: SelectedFormMachineDisposition::RetainedV1,
            code: Default::default(),
            address: machine_code::SelectedFormAddressHandle::default(),
            footprint: Default::default(),
            state: SelectedFormEncodingState::DeferredControl {
                reason: machine_code::DeferredControlEncodingReason::RequiresResolvedBranchLayout,
                alternatives: Arc::new(alternatives),
            },
        })
        .collect();
    EncodedControlIndex::new(&rows).unwrap()
}

fn aarch64_jump_alternatives() -> EncodedControlAlternatives {
    EncodedControlAlternatives {
        baseline: EncodedBranchAlternative {
            alternative: MachineAlternativeKey {
                family: MachineAlternativeFamily::Jump,
                variant: 0,
            },
            bytes: 0x1400_0000_u32.to_le_bytes().to_vec(), // b #0
            field: BranchDisplacementField::Aarch64Branch26,
            field_offset: 0,
            reference_offset: 0,
            footprint: empty_footprint(),
        },
        widened: None,
        shortened: None,
    }
}

fn aarch64_cbz_alternatives() -> EncodedControlAlternatives {
    EncodedControlAlternatives {
        baseline: EncodedBranchAlternative {
            alternative: MachineAlternativeKey {
                family: MachineAlternativeFamily::BranchIfZeroI64,
                variant: 0,
            },
            bytes: 0xb400_0000_u32.to_le_bytes().to_vec(), // cbz x0, #0
            field: BranchDisplacementField::Aarch64Conditional19,
            field_offset: 0,
            reference_offset: 0,
            footprint: empty_footprint(),
        },
        widened: None,
        shortened: None,
    }
}

fn x86_jump_alternatives() -> EncodedControlAlternatives {
    EncodedControlAlternatives {
        baseline: EncodedBranchAlternative {
            alternative: MachineAlternativeKey {
                family: MachineAlternativeFamily::Jump,
                variant: 0,
            },
            bytes: vec![0xe9, 0, 0, 0, 0],
            field: BranchDisplacementField::Relative32,
            field_offset: 1,
            reference_offset: 5,
            footprint: empty_footprint(),
        },
        widened: None,
        shortened: None,
    }
}

fn x86_jz_alternatives() -> EncodedControlAlternatives {
    EncodedControlAlternatives {
        baseline: EncodedBranchAlternative {
            alternative: MachineAlternativeKey {
                family: MachineAlternativeFamily::ConditionalBranchZero,
                variant: 0,
            },
            bytes: vec![0x0f, 0x84, 0, 0, 0, 0],
            field: BranchDisplacementField::Relative32,
            field_offset: 2,
            reference_offset: 6,
            footprint: empty_footprint(),
        },
        widened: None,
        shortened: Some(EncodedBranchAlternative {
            alternative: MachineAlternativeKey {
                family: MachineAlternativeFamily::ConditionalBranchZero,
                variant: 0,
            },
            bytes: vec![0x74, 0],
            field: BranchDisplacementField::Relative8,
            field_offset: 1,
            reference_offset: 2,
            footprint: empty_footprint(),
        }),
    }
}

fn build_fragment(
    machine_id: MachineId,
    blocks: Vec<(SelectedBlockId, Vec<FunctionFragmentInstructionSpan>)>,
) -> FunctionFragment {
    let mut bytes = Vec::new();
    let mut spans = Vec::with_capacity(blocks.len());
    for (block_id, mut instructions) in blocks {
        let block_start = bytes.len() as u64;
        for row in &mut instructions {
            row.offset = bytes.len() as u64;
            bytes.extend_from_slice(&row.bytes);
        }
        let byte_count = bytes.len() as u64 - block_start;
        spans.push(FunctionFragmentBlockSpan {
            block: block_id,
            offset: block_start,
            byte_count,
            instructions,
        });
    }
    let byte_count = bytes.len() as u64;
    FunctionFragment {
        machine: machine_id,
        attachment: None,
        provenance: TerminalPsiProvenance::default(),
        byte_count,
        bytes,
        blocks: spans,
    }
}

#[test]
fn parses_text_kv_and_json_pgo_profiles_deterministically() {
    let mut manual = PgoProfile::empty();
    assert!(manual.is_empty());
    manual.record_edge(machine(1), SelectedBlockId(0), SelectedBlockId(2), 55);
    assert!(!manual.is_empty());
    assert_eq!(
        manual.edge_count(machine(1), SelectedBlockId(0), SelectedBlockId(2)),
        Some(55)
    );

    let text = "\
        # Comment line\n\
        1 0 2 1000\n\
        1:0->1=5 // inline comment\n\
        machine=2 src=3 dst=4 count=42\n\
    ";
    let parsed = PgoProfile::parse(text).unwrap();
    assert_eq!(
        parsed.edge_count(machine(1), SelectedBlockId(0), SelectedBlockId(2)),
        Some(1000)
    );
    assert_eq!(
        parsed.edge_count(machine(1), SelectedBlockId(0), SelectedBlockId(1)),
        Some(5)
    );
    assert_eq!(
        parsed.edge_count(machine(2), SelectedBlockId(3), SelectedBlockId(4)),
        Some(42)
    );
    assert_eq!(
        parsed.edge_count(machine(9), SelectedBlockId(0), SelectedBlockId(1)),
        None
    );

    let json = r#"{"edges": [{"machine": 1, "src": 10, "dst": 20, "count": 9999}]}"#;
    let parsed_json = PgoProfile::parse(json).unwrap();
    assert_eq!(
        parsed_json.edge_count(machine(1), SelectedBlockId(10), SelectedBlockId(20)),
        Some(9999)
    );

    let json_array = r#"[{"machine": 3, "src": 1, "dst": 2, "count": 7}]"#;
    let parsed_arr = PgoProfile::parse(json_array).unwrap();
    assert_eq!(
        parsed_arr.edge_count(machine(3), SelectedBlockId(1), SelectedBlockId(2)),
        Some(7)
    );

    assert!(PgoProfile::parse("1 2 3").is_err());
    assert!(PgoProfile::parse(r#"{"bad": []}"#).is_err());
}

#[test]
fn static_priors_sink_cold_trap_block_to_tail_and_pack_hot_loop_contiguously() {
    // Original layout:
    //   B0 (entry): jump -> B1 (elided)
    //   B1 (loop header): cbz x0 -> B3 (taken = hot loop body), fallthrough -> B2 (cold trap!)
    //   B2 (cold trap): brk #1 (inline between loop header and loop body!)
    //   B3 (hot loop body): nop; jump -> B1 (back-edge)
    let m = machine(1);
    let b0 = SelectedBlockId(0);
    let b1 = SelectedBlockId(1);
    let b2 = SelectedBlockId(2);
    let b3 = SelectedBlockId(3);

    let jmp_0_to_1 = FunctionFragmentInstructionSpan {
        instruction: SelectedInstructionId(1),
        alternative: MachineAlternativeKey {
            family: MachineAlternativeFamily::Jump,
            variant: 0,
        },
        offset: 0,
        bytes: machine_code::InstructionBytes::empty(), // elided fallthrough to B1
        branch: Some(std::sync::Arc::new(ResolvedBranchEvidence::Jump(
            ResolvedJumpEvidence {
                source_block: b0,
                target_edge: Some(edge(1)),
                target_block: b1,
                target_offset: 0,
                byte_displacement: 0,
                decoded_effects: std::sync::Arc::new(empty_effects()),
            },
        ))),
        internal_machine_fixup: None,
        normalized_foreign_call_fixup: None,
        image_address_fixup: None,
        provenance: empty_provenance(),
        control: FunctionFragmentControlProvenance::None,
    };

    let cbz_b1 = FunctionFragmentInstructionSpan {
        instruction: SelectedInstructionId(2),
        alternative: MachineAlternativeKey {
            family: MachineAlternativeFamily::BranchIfZeroI64,
            variant: 0,
        },
        offset: 0,
        bytes: (0xb400_0000_u32.to_le_bytes().to_vec()).into(),
        branch: Some(std::sync::Arc::new(ResolvedBranchEvidence::Conditional(
            ResolvedConditionalBranchEvidence {
                predicate: ResolvedConditionalBranchPredicate::BranchIfZeroI64V1,
                source_block: b1,
                when_taken_edge: Some(edge(2)),
                when_taken_block: b3,
                when_taken_offset: 0,
                when_fallthrough_edge: Some(edge(3)),
                when_fallthrough_block: b2,
                when_fallthrough_offset: 0,
                byte_displacement: 0,
                decoded_register_reads: std::sync::Arc::from([]),
                decoded_effects: std::sync::Arc::new(empty_effects()),
            },
        ))),
        internal_machine_fixup: None,
        normalized_foreign_call_fixup: None,
        image_address_fixup: None,
        provenance: empty_provenance(),
        control: FunctionFragmentControlProvenance::None,
    };

    let jmp_3_to_1 = FunctionFragmentInstructionSpan {
        instruction: SelectedInstructionId(5),
        alternative: MachineAlternativeKey {
            family: MachineAlternativeFamily::Jump,
            variant: 0,
        },
        offset: 0,
        bytes: (0x1400_0000_u32.to_le_bytes().to_vec()).into(),
        branch: Some(std::sync::Arc::new(ResolvedBranchEvidence::Jump(
            ResolvedJumpEvidence {
                source_block: b3,
                target_edge: Some(edge(4)),
                target_block: b1,
                target_offset: 0,
                byte_displacement: 0,
                decoded_effects: std::sync::Arc::new(empty_effects()),
            },
        ))),
        internal_machine_fixup: None,
        normalized_foreign_call_fixup: None,
        image_address_fixup: None,
        provenance: empty_provenance(),
        control: FunctionFragmentControlProvenance::None,
    };

    let mut fragment = build_fragment(
        m,
        vec![
            (b0, vec![aarch64_nop_row(0, 0), jmp_0_to_1]),
            (b1, vec![cbz_b1]),
            (b2, vec![aarch64_trap_row(3, 0)]),
            (b3, vec![aarch64_nop_row(4, 0), jmp_3_to_1]),
        ],
    );
    let controls = make_control_index(vec![
        (SelectedInstructionId(1), aarch64_jump_alternatives()),
        (SelectedInstructionId(2), aarch64_cbz_alternatives()),
        (SelectedInstructionId(5), aarch64_jump_alternatives()),
    ]);

    let source = fragment.clone();
    let profile = PgoProfile::empty();
    let mut epilogues = Vec::new();
    let resolved_controls = reorder_function_fragment(
        &mut fragment,
        &mut epilogues,
        Architecture::Aarch64,
        &controls,
        &profile,
    )
    .unwrap();
    patch_branches(
        &mut fragment,
        &mut epilogues,
        Architecture::Aarch64,
        &resolved_controls,
    )
    .unwrap();

    // Entry block is strictly first; hot loop body (B3) falls through from B1;
    // cold trap block (B2) is sunk to the very end!
    let order: Vec<SelectedBlockId> = fragment.blocks.iter().map(|b| b.block).collect();
    assert_eq!(order, vec![b0, b1, b3, b2]);

    // B1's branch was flipped from BranchIfZeroI64V1 (cbz) to BranchIfNonZeroI64V1 (cbnz)
    // so B3 is the 0-cycle fallthrough and B2 is the taken cold target.
    let b1_branch = fragment.blocks[1].instructions[0]
        .branch
        .as_deref()
        .unwrap();
    let ResolvedBranchEvidence::Conditional(cond) = b1_branch else {
        panic!("expected conditional branch in B1");
    };
    assert_eq!(
        cond.predicate,
        ResolvedConditionalBranchPredicate::BranchIfNonZeroI64V1
    );
    assert_eq!(cond.when_fallthrough_block, b3);
    assert_eq!(cond.when_taken_block, b2);
    assert_eq!(cond.when_fallthrough_offset, fragment.blocks[2].offset);
    assert_eq!(cond.when_taken_offset, fragment.blocks[3].offset);

    // Deterministic replay matches and every branch validates cleanly.
    let (replayed, replay_controls) =
        replay_reordered_source(&source, Architecture::Aarch64, &controls, &profile).unwrap();
    assert_eq!(replay_controls, resolved_controls);
    for (source_block, cand_blk) in replayed.blocks.iter().zip(&fragment.blocks) {
        for (source_row, cand_row) in source_block.instructions.iter().zip(&cand_blk.instructions) {
            if let Some(src_branch) = source_row.branch.as_deref() {
                validate_branch_row(
                    src_branch,
                    source_row.bytes.is_empty(),
                    cand_row,
                    &cand_row.bytes,
                    Architecture::Aarch64,
                    &replay_controls,
                    |bid| {
                        fragment
                            .blocks
                            .iter()
                            .find(|b| b.block == bid)
                            .map(|b| b.offset)
                    },
                )
                .unwrap();
            }
        }
    }
}

#[test]
fn conditional_call_block_stays_warm_statically_and_sinks_with_empirical_profile_on_x86_64() {
    // Ordinary returning conditional call blocks (such as AV1 hot AC-coefficient
    // helpers) must NOT be statically sunk to the tail; they sink only when an
    // empirical PGO profile reports they are cold.
    let m = machine(2);
    let b0 = SelectedBlockId(0);
    let b1_refill = SelectedBlockId(1);
    let b2_fast = SelectedBlockId(2);

    let jz_b0 = FunctionFragmentInstructionSpan {
        instruction: SelectedInstructionId(10),
        alternative: MachineAlternativeKey {
            family: MachineAlternativeFamily::ConditionalBranchZero,
            variant: 0,
        },
        offset: 0,
        bytes: (vec![0x0f, 0x84, 0, 0, 0, 0]).into(),
        branch: Some(std::sync::Arc::new(ResolvedBranchEvidence::Conditional(
            ResolvedConditionalBranchEvidence {
                predicate: ResolvedConditionalBranchPredicate::ZeroV1,
                source_block: b0,
                when_taken_edge: Some(edge(10)),
                when_taken_block: b2_fast,
                when_taken_offset: 0,
                when_fallthrough_edge: Some(edge(11)),
                when_fallthrough_block: b1_refill,
                when_fallthrough_offset: 0,
                byte_displacement: 0,
                decoded_register_reads: std::sync::Arc::from([]),
                decoded_effects: std::sync::Arc::new(empty_effects()),
            },
        ))),
        internal_machine_fixup: None,
        normalized_foreign_call_fixup: None,
        image_address_fixup: None,
        provenance: empty_provenance(),
        control: FunctionFragmentControlProvenance::None,
    };

    let call_refill = FunctionFragmentInstructionSpan {
        instruction: SelectedInstructionId(11),
        alternative: MachineAlternativeKey {
            family: MachineAlternativeFamily::Load64,
            variant: 0,
        },
        offset: 0,
        bytes: (vec![0x90]).into(),
        branch: None,
        internal_machine_fixup: None,
        normalized_foreign_call_fixup: None,
        image_address_fixup: None,
        provenance: empty_provenance(),
        control: FunctionFragmentControlProvenance::InternalCall {
            target: SelectedCallTarget::Machine(machine(99)),
            owner: CallSiteOwner::Operation(op(2)),
        },
    };

    let jmp_refill_to_fast = FunctionFragmentInstructionSpan {
        instruction: SelectedInstructionId(12),
        alternative: MachineAlternativeKey {
            family: MachineAlternativeFamily::Jump,
            variant: 0,
        },
        offset: 0,
        bytes: machine_code::InstructionBytes::empty(), // originally elided fallthrough to B2
        branch: Some(std::sync::Arc::new(ResolvedBranchEvidence::Jump(
            ResolvedJumpEvidence {
                source_block: b1_refill,
                target_edge: Some(edge(12)),
                target_block: b2_fast,
                target_offset: 0,
                byte_displacement: 0,
                decoded_effects: std::sync::Arc::new(empty_effects()),
            },
        ))),
        internal_machine_fixup: None,
        normalized_foreign_call_fixup: None,
        image_address_fixup: None,
        provenance: empty_provenance(),
        control: FunctionFragmentControlProvenance::None,
    };

    let ret_fast = FunctionFragmentInstructionSpan {
        instruction: SelectedInstructionId(13),
        alternative: MachineAlternativeKey {
            family: MachineAlternativeFamily::Load64,
            variant: 0,
        },
        offset: 0,
        bytes: (vec![0xc3]).into(),
        branch: None,
        internal_machine_fixup: None,
        normalized_foreign_call_fixup: None,
        image_address_fixup: None,
        provenance: empty_provenance(),
        control: FunctionFragmentControlProvenance::Return {
            psi_return_edge: edge(13),
        },
    };

    let controls = make_control_index(vec![
        (SelectedInstructionId(10), x86_jz_alternatives()),
        (SelectedInstructionId(12), x86_jump_alternatives()),
    ]);

    // 1. Static priors (empty profile): ordinary conditional call block stays warm/inline.
    let mut static_fragment = build_fragment(
        m,
        vec![
            (b0, vec![jz_b0.clone()]),
            (
                b1_refill,
                vec![call_refill.clone(), jmp_refill_to_fast.clone()],
            ),
            (b2_fast, vec![ret_fast.clone()]),
        ],
    );
    let weights = FunctionBranchWeights::analyze(&static_fragment, &PgoProfile::empty());
    assert!(!weights.is_cold[1]);
    let mut static_epilogues: Vec<FunctionAppliedFrameEpilogue> = Vec::new();
    let static_resolved = reorder_function_fragment(
        &mut static_fragment,
        &mut static_epilogues,
        Architecture::X86_64,
        &controls,
        &PgoProfile::empty(),
    )
    .unwrap();
    patch_branches(
        &mut static_fragment,
        &mut static_epilogues,
        Architecture::X86_64,
        &static_resolved,
    )
    .unwrap();
    let static_order: Vec<SelectedBlockId> =
        static_fragment.blocks.iter().map(|b| b.block).collect();
    assert_eq!(static_order, vec![b0, b1_refill, b2_fast]);
    assert_eq!(
        static_fragment.blocks[0].instructions[0].bytes[0..2],
        [0x0f, 0x84]
    ); // jz kept

    // 2. Empirical profile marking b0->b1_refill cold (0) and b0->b2_fast hot (1000):
    // fast path falls straight through after B0, cold refill call sinks to tail, and its
    // previously-elided jump back to B2 is cleanly un-elided and patched.
    let mut profile = PgoProfile::empty();
    profile.record_edge(m, b0, b2_fast, 1000);
    profile.record_edge(m, b0, b1_refill, 0);
    let mut fragment = build_fragment(
        m,
        vec![
            (b0, vec![jz_b0]),
            (b1_refill, vec![call_refill, jmp_refill_to_fast]),
            (b2_fast, vec![ret_fast]),
        ],
    );
    let mut epilogues: Vec<FunctionAppliedFrameEpilogue> = Vec::new();
    let resolved_controls = reorder_function_fragment(
        &mut fragment,
        &mut epilogues,
        Architecture::X86_64,
        &controls,
        &profile,
    )
    .unwrap();
    patch_branches(
        &mut fragment,
        &mut epilogues,
        Architecture::X86_64,
        &resolved_controls,
    )
    .unwrap();

    let order: Vec<SelectedBlockId> = fragment.blocks.iter().map(|b| b.block).collect();
    assert_eq!(order, vec![b0, b2_fast, b1_refill]);
    assert_eq!(fragment.blocks[0].instructions[0].bytes[0..2], [0x0f, 0x85]); // jnz
    assert_eq!(fragment.blocks[2].instructions[1].bytes.len(), 5); // un-elided jmp rel32
}

#[test]
fn empirical_pgo_profile_overrides_static_priors_and_inverts_placement() {
    // B0 branches conditionally to B1 (fallthrough) or B2 (taken); both return.
    let m = machine(5);
    let b0 = SelectedBlockId(0);
    let b1 = SelectedBlockId(1);
    let b2 = SelectedBlockId(2);

    let make_diamond = || {
        let cbz = FunctionFragmentInstructionSpan {
            instruction: SelectedInstructionId(20),
            alternative: MachineAlternativeKey {
                family: MachineAlternativeFamily::BranchIfZeroI64,
                variant: 0,
            },
            offset: 0,
            bytes: (0xb400_0000_u32.to_le_bytes().to_vec()).into(),
            branch: Some(std::sync::Arc::new(ResolvedBranchEvidence::Conditional(
                ResolvedConditionalBranchEvidence {
                    predicate: ResolvedConditionalBranchPredicate::BranchIfZeroI64V1,
                    source_block: b0,
                    when_taken_edge: Some(edge(20)),
                    when_taken_block: b2,
                    when_taken_offset: 0,
                    when_fallthrough_edge: Some(edge(21)),
                    when_fallthrough_block: b1,
                    when_fallthrough_offset: 0,
                    byte_displacement: 0,
                    decoded_register_reads: std::sync::Arc::from([]),
                    decoded_effects: std::sync::Arc::new(empty_effects()),
                },
            ))),
            internal_machine_fixup: None,
            normalized_foreign_call_fixup: None,
            image_address_fixup: None,
            provenance: empty_provenance(),
            control: FunctionFragmentControlProvenance::None,
        };
        build_fragment(
            m,
            vec![
                (b0, vec![cbz]),
                (b1, vec![aarch64_ret_row(21, 0, 22)]),
                (b2, vec![aarch64_ret_row(22, 0, 23)]),
            ],
        )
    };
    let controls = make_control_index(vec![(
        SelectedInstructionId(20),
        aarch64_cbz_alternatives(),
    )]);

    // Profile A: B0 -> B1 is hot (10_000), B0 -> B2 is cold (1) -> keep [B0, B1, B2].
    let profile_a = PgoProfile::parse("5 0 1 10000\n5 0 2 1\n").unwrap();
    let mut frag_a = make_diamond();
    let mut ep_a = Vec::new();
    let ctrl_a = reorder_function_fragment(
        &mut frag_a,
        &mut ep_a,
        Architecture::Aarch64,
        &controls,
        &profile_a,
    )
    .unwrap();
    patch_branches(&mut frag_a, &mut ep_a, Architecture::Aarch64, &ctrl_a).unwrap();
    assert_eq!(
        frag_a.blocks.iter().map(|b| b.block).collect::<Vec<_>>(),
        vec![b0, b1, b2]
    );

    // Profile B: flip frequencies (B0 -> B2 = 10_000, B0 -> B1 = 1) -> invert to [B0, B2, B1]!
    let profile_b = PgoProfile::parse("5 0 1 1\n5 0 2 10000\n").unwrap();
    let mut frag_b = make_diamond();
    let mut ep_b = Vec::new();
    let ctrl_b = reorder_function_fragment(
        &mut frag_b,
        &mut ep_b,
        Architecture::Aarch64,
        &controls,
        &profile_b,
    )
    .unwrap();
    patch_branches(&mut frag_b, &mut ep_b, Architecture::Aarch64, &ctrl_b).unwrap();
    assert_eq!(
        frag_b.blocks.iter().map(|b| b.block).collect::<Vec<_>>(),
        vec![b0, b2, b1]
    );
}

#[test]
fn negative_soundness_entry_block_never_moves_even_under_hot_backedge() {
    // Entry block B0 is also a loop header targeted by a super-hot back-edge from B1.
    // B0 must remain strictly at index 0, and every branch target must still resolve cleanly.
    let m = machine(7);
    let b0 = SelectedBlockId(0);
    let b1 = SelectedBlockId(1);
    let b2 = SelectedBlockId(2);

    let cbz_b0 = FunctionFragmentInstructionSpan {
        instruction: SelectedInstructionId(30),
        alternative: MachineAlternativeKey {
            family: MachineAlternativeFamily::BranchIfZeroI64,
            variant: 0,
        },
        offset: 0,
        bytes: (0xb400_0000_u32.to_le_bytes().to_vec()).into(),
        branch: Some(std::sync::Arc::new(ResolvedBranchEvidence::Conditional(
            ResolvedConditionalBranchEvidence {
                predicate: ResolvedConditionalBranchPredicate::BranchIfZeroI64V1,
                source_block: b0,
                when_taken_edge: Some(edge(30)),
                when_taken_block: b2,
                when_taken_offset: 0,
                when_fallthrough_edge: Some(edge(31)),
                when_fallthrough_block: b1,
                when_fallthrough_offset: 0,
                byte_displacement: 0,
                decoded_register_reads: std::sync::Arc::from([]),
                decoded_effects: std::sync::Arc::new(empty_effects()),
            },
        ))),
        internal_machine_fixup: None,
        normalized_foreign_call_fixup: None,
        image_address_fixup: None,
        provenance: empty_provenance(),
        control: FunctionFragmentControlProvenance::None,
    };

    let backedge_b1_to_b0 = FunctionFragmentInstructionSpan {
        instruction: SelectedInstructionId(31),
        alternative: MachineAlternativeKey {
            family: MachineAlternativeFamily::Jump,
            variant: 0,
        },
        offset: 0,
        bytes: (0x1400_0000_u32.to_le_bytes().to_vec()).into(),
        branch: Some(std::sync::Arc::new(ResolvedBranchEvidence::Jump(
            ResolvedJumpEvidence {
                source_block: b1,
                target_edge: Some(edge(32)),
                target_block: b0,
                target_offset: 0,
                byte_displacement: 0,
                decoded_effects: std::sync::Arc::new(empty_effects()),
            },
        ))),
        internal_machine_fixup: None,
        normalized_foreign_call_fixup: None,
        image_address_fixup: None,
        provenance: empty_provenance(),
        control: FunctionFragmentControlProvenance::None,
    };

    let mut fragment = build_fragment(
        m,
        vec![
            (b0, vec![cbz_b0]),
            (b1, vec![aarch64_nop_row(32, 0), backedge_b1_to_b0]),
            (b2, vec![aarch64_ret_row(33, 0, 33)]),
        ],
    );
    let controls = make_control_index(vec![
        (SelectedInstructionId(30), aarch64_cbz_alternatives()),
        (SelectedInstructionId(31), aarch64_jump_alternatives()),
    ]);
    let profile = PgoProfile::parse("7 1 0 1000000\n7 0 1 1000000\n7 0 2 1\n").unwrap();
    let weights = FunctionBranchWeights::analyze(&fragment, &profile);
    assert!(!weights.is_cold[0]);
    assert!(weights.in_loop[0]);
    assert!(weights.in_loop[1]);

    let mut epilogues = Vec::new();
    let resolved_controls = reorder_function_fragment(
        &mut fragment,
        &mut epilogues,
        Architecture::Aarch64,
        &controls,
        &profile,
    )
    .unwrap();
    patch_branches(
        &mut fragment,
        &mut epilogues,
        Architecture::Aarch64,
        &resolved_controls,
    )
    .unwrap();

    // Entry block B0 MUST remain strictly at index 0!
    assert_eq!(fragment.blocks[0].block, b0);
    assert_eq!(fragment.blocks[0].offset, 0);
    // Back-edge jump in B1 still targets B0 at offset 0.
    let jmp = fragment.blocks[1].instructions[1]
        .branch
        .as_deref()
        .unwrap();
    let ResolvedBranchEvidence::Jump(j) = jmp else {
        panic!("expected back-edge jump in B1");
    };
    assert_eq!(j.target_block, b0);
    assert_eq!(j.target_offset, 0);

    // Double-check predicate inversion is an exact involution across all predicates.
    for pred in [
        ResolvedConditionalBranchPredicate::NonZeroV1,
        ResolvedConditionalBranchPredicate::ZeroV1,
        ResolvedConditionalBranchPredicate::BranchIfNonZeroI64V1,
        ResolvedConditionalBranchPredicate::BranchIfZeroI64V1,
        ResolvedConditionalBranchPredicate::U64LessThanV1,
        ResolvedConditionalBranchPredicate::U64GreaterOrEqualV1,
        ResolvedConditionalBranchPredicate::I64LessThanV1,
        ResolvedConditionalBranchPredicate::I64GreaterOrEqualV1,
        ResolvedConditionalBranchPredicate::U64LessOrEqualV1,
        ResolvedConditionalBranchPredicate::U64GreaterThanV1,
    ] {
        assert_eq!(invert_predicate(invert_predicate(pred)), pred);
    }
    let flipped = invert_control_alternatives(
        Architecture::Aarch64,
        &aarch64_cbz_alternatives(),
        ResolvedConditionalBranchPredicate::BranchIfNonZeroI64V1,
    )
    .unwrap();
    assert_eq!(
        flipped.baseline.bytes,
        0xb500_0000_u32.to_le_bytes().to_vec()
    );
}

#[test]
fn preserves_implicit_fallthrough_adjacency_and_rejects_mid_block_branches() {
    let m = machine(11);
    let b0 = SelectedBlockId(0);
    let b1 = SelectedBlockId(1);
    let b2 = SelectedBlockId(2);

    let jz_b0 = FunctionFragmentInstructionSpan {
        instruction: SelectedInstructionId(40),
        alternative: MachineAlternativeKey {
            family: MachineAlternativeFamily::ConditionalBranchZero,
            variant: 0,
        },
        offset: 0,
        bytes: (vec![0x0f, 0x84, 0, 0, 0, 0]).into(),
        branch: Some(std::sync::Arc::new(ResolvedBranchEvidence::Conditional(
            ResolvedConditionalBranchEvidence {
                predicate: ResolvedConditionalBranchPredicate::ZeroV1,
                source_block: b0,
                when_taken_edge: Some(edge(40)),
                when_taken_block: b2,
                when_taken_offset: 0,
                when_fallthrough_edge: Some(edge(41)),
                when_fallthrough_block: b1,
                when_fallthrough_offset: 0,
                byte_displacement: 0,
                decoded_register_reads: std::sync::Arc::from([]),
                decoded_effects: std::sync::Arc::new(empty_effects()),
            },
        ))),
        internal_machine_fixup: None,
        normalized_foreign_call_fixup: None,
        image_address_fixup: None,
        provenance: empty_provenance(),
        control: FunctionFragmentControlProvenance::None,
    };

    let ret_b2 = FunctionFragmentInstructionSpan {
        instruction: SelectedInstructionId(43),
        alternative: MachineAlternativeKey {
            family: MachineAlternativeFamily::Load64,
            variant: 0,
        },
        offset: 0,
        bytes: (vec![0xc3]).into(),
        branch: None,
        internal_machine_fixup: None,
        normalized_foreign_call_fixup: None,
        image_address_fixup: None,
        provenance: empty_provenance(),
        control: FunctionFragmentControlProvenance::Return {
            psi_return_edge: edge(43),
        },
    };

    let controls = make_control_index(vec![(SelectedInstructionId(40), x86_jz_alternatives())]);
    // Empirical profile strongly favors B0 -> B2 over B0 -> B1.
    let mut profile = PgoProfile::empty();
    profile.record_edge(m, b0, b2, 10_000);
    profile.record_edge(m, b0, b1, 1);

    // Negative twin 1: B1 has no branch and no exiting control, so it falls through implicitly
    // into B2. B0 must NOT flip to pull B2 ahead of B1!
    let mut implicit_fall_frag = build_fragment(
        m,
        vec![
            (b0, vec![jz_b0.clone()]),
            (b1, vec![aarch64_nop_row(41, 0)]),
            (b2, vec![ret_b2.clone()]),
        ],
    );
    let mut ep = Vec::new();
    let _ = reorder_function_fragment(
        &mut implicit_fall_frag,
        &mut ep,
        Architecture::X86_64,
        &controls,
        &profile,
    )
    .unwrap();
    let order: Vec<SelectedBlockId> = implicit_fall_frag.blocks.iter().map(|b| b.block).collect();
    assert_eq!(order, vec![b0, b1, b2]);

    // Positive twin: when B1 terminates with an explicit Return (no fallthrough into B2),
    // B0 flips so hot target B2 falls straight through after B0.
    let ret_b1 = FunctionFragmentInstructionSpan {
        instruction: SelectedInstructionId(42),
        control: FunctionFragmentControlProvenance::Return {
            psi_return_edge: edge(42),
        },
        ..ret_b2.clone()
    };
    let mut explicit_exit_frag = build_fragment(
        m,
        vec![
            (b0, vec![jz_b0.clone()]),
            (b1, vec![ret_b1.clone()]),
            (b2, vec![ret_b2.clone()]),
        ],
    );
    let mut ep2 = Vec::new();
    let _ = reorder_function_fragment(
        &mut explicit_exit_frag,
        &mut ep2,
        Architecture::X86_64,
        &controls,
        &profile,
    )
    .unwrap();
    let order2: Vec<SelectedBlockId> = explicit_exit_frag.blocks.iter().map(|b| b.block).collect();
    assert_eq!(order2, vec![b0, b2, b1]);

    // Negative twin 2: a branch appearing before the last instruction in B0 fails closed.
    let mut mid_branch_frag = build_fragment(
        m,
        vec![
            (b0, vec![jz_b0, aarch64_nop_row(44, 0)]),
            (b1, vec![ret_b1]),
            (b2, vec![ret_b2]),
        ],
    );
    let mut ep3 = Vec::new();
    let _ = reorder_function_fragment(
        &mut mid_branch_frag,
        &mut ep3,
        Architecture::X86_64,
        &controls,
        &profile,
    )
    .unwrap();
    let order3: Vec<SelectedBlockId> = mid_branch_frag.blocks.iter().map(|b| b.block).collect();
    assert_eq!(order3, vec![b0, b1, b2]);
}

#[test]
fn static_loop_refill_falls_out_of_line_on_both_targets() {
    use ResolvedConditionalBranchPredicate as Predicate;
    for (architecture, conditional, jump, predicate, inverted, nop, ret) in [
        (
            Architecture::X86_64,
            x86_jz_alternatives(),
            x86_jump_alternatives(),
            Predicate::ZeroV1,
            Predicate::NonZeroV1,
            vec![0x90],
            vec![0xc3],
        ),
        (
            Architecture::Aarch64,
            aarch64_cbz_alternatives(),
            aarch64_jump_alternatives(),
            Predicate::BranchIfZeroI64V1,
            Predicate::BranchIfNonZeroI64V1,
            0xd503201f_u32.to_le_bytes().to_vec(),
            0xd65f03c0_u32.to_le_bytes().to_vec(),
        ),
    ] {
        let [header, refill, body, latch, exit] = [0, 1, 2, 3, 4].map(SelectedBlockId);
        let branch = |id, source_block, when_taken_block, when_fallthrough_block| {
            FunctionFragmentInstructionSpan {
                alternative: conditional.baseline.alternative,
                bytes: (conditional.baseline.bytes.clone()).into(),
                branch: Some(std::sync::Arc::new(ResolvedBranchEvidence::Conditional(
                    ResolvedConditionalBranchEvidence {
                        predicate,
                        source_block,
                        when_taken_block,
                        when_fallthrough_block,
                        when_taken_edge: Some(edge(u64::from(id) * 2)),
                        when_fallthrough_edge: Some(edge(u64::from(id) * 2 + 1)),
                        when_taken_offset: 0,
                        when_fallthrough_offset: 0,
                        byte_displacement: 0,
                        decoded_register_reads: std::sync::Arc::from([]),
                        decoded_effects: std::sync::Arc::new(empty_effects()),
                    },
                ))),
                ..aarch64_nop_row(id, 0)
            }
        };
        let join = |id, source_block| FunctionFragmentInstructionSpan {
            alternative: jump.baseline.alternative,
            bytes: (jump.baseline.bytes.clone()).into(),
            branch: Some(std::sync::Arc::new(ResolvedBranchEvidence::Jump(
                ResolvedJumpEvidence {
                    source_block,
                    target_edge: Some(edge(u64::from(id) + 20)),
                    target_block: latch,
                    target_offset: 0,
                    byte_displacement: 0,
                    decoded_effects: std::sync::Arc::new(empty_effects()),
                },
            ))),
            ..aarch64_nop_row(id, 0)
        };
        let call = FunctionFragmentInstructionSpan {
            bytes: (nop.clone()).into(),
            control: FunctionFragmentControlProvenance::InternalCall {
                target: SelectedCallTarget::Machine(machine(99)),
                owner: CallSiteOwner::Operation(op(2)),
            },
            ..aarch64_nop_row(2, 0)
        };
        let mut fragment = build_fragment(
            machine(1),
            vec![
                (header, vec![branch(1, header, body, refill)]),
                (refill, vec![call, join(3, refill)]),
                (
                    body,
                    vec![
                        FunctionFragmentInstructionSpan {
                            bytes: (nop).into(),
                            ..aarch64_nop_row(4, 0)
                        },
                        join(5, body),
                    ],
                ),
                (latch, vec![branch(6, latch, header, exit)]),
                (
                    exit,
                    vec![FunctionFragmentInstructionSpan {
                        bytes: (ret).into(),
                        ..aarch64_ret_row(7, 0, 7)
                    }],
                ),
            ],
        );
        // A direct bypass also identifies a private multi-block arm
        // with no call. Its shared latch and exit must remain warm.
        let optional = build_fragment(
            machine(1),
            vec![
                (header, vec![branch(1, header, latch, refill)]),
                (refill, vec![fragment.blocks[2].instructions[0].clone()]),
                (body, vec![join(5, body)]),
                (latch, vec![branch(6, latch, header, exit)]),
                (exit, fragment.blocks[4].instructions.clone()),
            ],
        );
        let weights = FunctionBranchWeights::analyze(&optional, &PgoProfile::empty());
        assert_eq!(weights.is_cold, [false, true, true, false, false]);
        assert_eq!(
            super::compute_block_order(&optional, &weights, |_| true).order,
            [0, 3, 4, 1, 2]
        );

        let mut profile = PgoProfile::empty();
        profile.record_edge(machine(1), header, refill, 1000);
        profile.record_edge(machine(1), header, body, 1);
        let measured = FunctionBranchWeights::analyze(&fragment, &profile);
        assert!(!measured.is_cold[1]);
        assert!(
            !super::compute_block_order(&fragment, &measured, |_| true).flipped_conditionals[0]
        );

        let controls = make_control_index(vec![
            (SelectedInstructionId(1), conditional.clone()),
            (SelectedInstructionId(3), jump.clone()),
            (SelectedInstructionId(5), jump),
            (SelectedInstructionId(6), conditional),
        ]);
        let mut epilogues = Vec::new();
        let resolved = reorder_function_fragment(
            &mut fragment,
            &mut epilogues,
            architecture,
            &controls,
            &PgoProfile::empty(),
        )
        .unwrap();
        patch_branches(&mut fragment, &mut epilogues, architecture, &resolved).unwrap();
        let blocks = &fragment.blocks;
        assert_eq!(
            blocks.iter().map(|block| block.block).collect::<Vec<_>>(),
            [header, body, latch, exit, refill]
        );
        let guard = &blocks[0].instructions[0];
        let Some(ResolvedBranchEvidence::Conditional(condition)) = guard.branch.as_deref() else {
            panic!("missing loop guard")
        };
        assert_eq!(condition.predicate, inverted);
        assert_eq!(condition.when_taken_edge, Some(edge(3)));
        assert_eq!(condition.when_taken_offset, blocks[4].offset);
        assert_eq!(condition.when_fallthrough_offset, blocks[1].offset);
        assert!(blocks[1].instructions[1].bytes.is_empty());
        assert!(!blocks[4].instructions[1].bytes.is_empty());
        if architecture == Architecture::X86_64 {
            assert_eq!(&fragment.bytes[..6], &[0x0f, 0x85, 8, 0, 0, 0]);
        } else {
            assert_eq!(&fragment.bytes[..4], &0xb5000080_u32.to_le_bytes());
        }
    }
}

#[test]
fn reordered_tail_call_block_keeps_its_epilogue() {
    // Original layout:
    //   B0 (entry): cbz x0 -> B2 (taken), fallthrough -> B1
    //   B1 (cold trap): brk #1
    //   B2: <frame epilogue> b target (tail call)
    // Static priors sink B1 to the tail, so B2 moves ahead of it. Frame application
    // places the shared epilogue before every return AND every tail call, so the
    // rebuilt layout must carry B2's epilogue along with it.
    let m = machine(1);
    let b0 = SelectedBlockId(0);
    let b1 = SelectedBlockId(1);
    let b2 = SelectedBlockId(2);

    let cbz_b0 = FunctionFragmentInstructionSpan {
        instruction: SelectedInstructionId(1),
        alternative: MachineAlternativeKey {
            family: MachineAlternativeFamily::BranchIfZeroI64,
            variant: 0,
        },
        offset: 0,
        bytes: (0xb400_0000_u32.to_le_bytes().to_vec()).into(),
        branch: Some(Arc::new(ResolvedBranchEvidence::Conditional(
            ResolvedConditionalBranchEvidence {
                predicate: ResolvedConditionalBranchPredicate::BranchIfZeroI64V1,
                source_block: b0,
                when_taken_edge: Some(edge(1)),
                when_taken_block: b2,
                when_taken_offset: 0,
                when_fallthrough_edge: Some(edge(2)),
                when_fallthrough_block: b1,
                when_fallthrough_offset: 0,
                byte_displacement: 0,
                decoded_register_reads: Arc::from([]),
                decoded_effects: Arc::new(empty_effects()),
            },
        ))),
        internal_machine_fixup: None,
        normalized_foreign_call_fixup: None,
        image_address_fixup: None,
        provenance: empty_provenance(),
        control: FunctionFragmentControlProvenance::None,
    };
    let tail_call = FunctionFragmentInstructionSpan {
        instruction: SelectedInstructionId(3),
        alternative: MachineAlternativeKey {
            family: MachineAlternativeFamily::Load64,
            variant: 0,
        },
        offset: 0,
        bytes: (0x1400_0000_u32.to_le_bytes().to_vec()).into(), // b target
        branch: None,
        internal_machine_fixup: None,
        normalized_foreign_call_fixup: None,
        image_address_fixup: None,
        provenance: empty_provenance(),
        control: FunctionFragmentControlProvenance::TailCall {
            target: SelectedCallTarget::Machine(machine(99)),
            owner: CallSiteOwner::Operation(op(3)),
            psi_return_edge: edge(9),
        },
    };

    let mut fragment = build_fragment(
        m,
        vec![
            (b0, vec![cbz_b0]),
            (b1, vec![aarch64_trap_row(2, 0)]),
            (b2, vec![tail_call]),
        ],
    );
    // Lay the epilogue (`ldp x29, x30, [sp], #16`) out ahead of the tail call.
    let epilogue_bytes = 0xa8c1_7bfd_u32.to_le_bytes();
    let epilogue_offset = fragment.blocks[2].offset;
    let epilogue_start = epilogue_offset as usize;
    fragment
        .bytes
        .splice(epilogue_start..epilogue_start, epilogue_bytes);
    fragment.byte_count += 4;
    fragment.blocks[2].byte_count += 4;
    fragment.blocks[2].instructions[0].offset += 4;
    let mut epilogues = vec![FunctionAppliedFrameEpilogue {
        block: b2,
        return_instruction: SelectedInstructionId(3),
        psi_return_edge: edge(9),
        function_offset: epilogue_offset,
        byte_count: 4,
    }];
    let controls = make_control_index(vec![(SelectedInstructionId(1), aarch64_cbz_alternatives())]);

    reorder_function_fragment(
        &mut fragment,
        &mut epilogues,
        Architecture::Aarch64,
        &controls,
        &PgoProfile::empty(),
    )
    .unwrap();

    let order: Vec<SelectedBlockId> = fragment.blocks.iter().map(|block| block.block).collect();
    assert_eq!(order, vec![b0, b2, b1]);
    assert_eq!(epilogues.len(), 1);
    let moved = &fragment.blocks[1];
    assert_eq!(epilogues[0].block, b2);
    assert_eq!(epilogues[0].function_offset, moved.offset);
    let moved_start = moved.offset as usize;
    assert_eq!(
        &fragment.bytes[moved_start..moved_start + 4],
        &epilogue_bytes
    );
    assert_eq!(moved.instructions[0].offset, moved.offset + 4);
}
