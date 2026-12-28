//! Collapse even/odd byte permutations, ZIP1/ZIP2 and wrapping ADD to
//! a pairwise byte addition. Require the exact immutable index vector,
//! and prove no intervening use or live-out of any removed temporary.
use crate::post_alloc_opt::{ForeignSiteSet, aarch64::decode::decode_aarch64};
use calling_conventions::MachineRegister;
use machine_code::{FunctionFragment, FunctionFragmentControlProvenance as Control};
use selected_instructions::{SelectedImageAddressReference as Ref, SelectedProgramContracts};

fn pair(
    [first_perm, second_perm, low_zip, high_zip, sum]: [u32; 5],
    order: u32,
    live: u32,
) -> Option<u32> {
    let destination_reg = |word: u32| word & 31;
    let first_source_reg = |word: u32| (word >> 5) & 31;
    let second_source_reg = |word: u32| (word >> 16) & 31;
    let instruction_opcode = |word: u32| word & 0xffe0_fc00;
    if instruction_opcode(first_perm) != 0x4e00_0000
        || instruction_opcode(second_perm) != 0x4e00_0000
        || second_source_reg(first_perm) != order
        || second_source_reg(second_perm) != order
        || destination_reg(first_perm) == order
        || destination_reg(first_perm) == first_source_reg(second_perm)
        || destination_reg(first_perm) == destination_reg(second_perm)
        || instruction_opcode(low_zip) != 0x4ec0_3800
        || instruction_opcode(high_zip) != 0x4ec0_7800
        || first_source_reg(low_zip) != destination_reg(first_perm)
        || second_source_reg(low_zip) != destination_reg(second_perm)
        || first_source_reg(high_zip) != destination_reg(first_perm)
        || second_source_reg(high_zip) != destination_reg(second_perm)
        || destination_reg(low_zip) == destination_reg(first_perm)
        || destination_reg(low_zip) == destination_reg(second_perm)
        || destination_reg(low_zip) == destination_reg(high_zip)
        || instruction_opcode(sum) != 0x4e20_8400
        || !((first_source_reg(sum) == destination_reg(low_zip)
            && second_source_reg(sum) == destination_reg(high_zip))
            || (first_source_reg(sum) == destination_reg(high_zip)
                && second_source_reg(sum) == destination_reg(low_zip)))
    {
        return None;
    }
    let temps = [first_perm, second_perm, low_zip, high_zip]
        .iter()
        .fold(0u32, |mask, &word| mask | (1 << destination_reg(word)));
    if temps & live & !(1 << destination_reg(sum)) != 0 {
        return None;
    }
    Some(
        0x4e20_bc00
            | (first_source_reg(second_perm) << 16)
            | (first_source_reg(first_perm) << 5)
            | destination_reg(sum),
    )
}
fn effects(instruction_word: u32) -> Option<(u32, u32)> {
    let first_source_mask = 1u32 << ((instruction_word >> 5) & 31);
    let second_source_mask = 1u32 << ((instruction_word >> 16) & 31);
    let destination_mask = 1u32 << (instruction_word & 31);
    if matches!(
        instruction_word & 0xffe0_fc00,
        0x4e00_0000
            | 0x4ec0_3800
            | 0x4ec0_7800
            | 0x4e20_8400
            | 0x4e20_bc00
            | 0x4e20_1c00
            | 0x4e60_1c00
            | 0x6e20_8c00
    ) {
        return Some((first_source_mask | second_source_mask, destination_mask));
    }
    if instruction_word & 0xffff_fc00 == 0x9e66_0000 {
        return Some((first_source_mask, 0));
    }
    let decoded = decode_aarch64(instruction_word);
    (!decoded.is_barrier && (decoded.reads | decoded.writes) >> 32 == 0).then_some((0, 0))
}
pub(in crate::post_alloc_opt) fn fold(
    fragment: &mut FunctionFragment,
    contracts: &SelectedProgramContracts,
) -> bool {
    let Some(abi) = contracts.function_abi(fragment.machine) else {
        return false;
    };
    if !abi.call_plan.policy.is_aapcs64()
        || abi.assembly_verbatim
        || abi.assembly_return.is_some()
        || abi.assembly_hardware_entry.is_some()
        || !abi.assembly_register_versions.is_empty()
    {
        return false;
    }
    let mut dead = 0u32;
    for &register in abi.call_plan.ordinary_clobbers.as_slice() {
        if let MachineRegister::Aarch64V(vector_reg @ (0..=7 | 16..=31)) = register {
            dead |= 1 << vector_reg;
        }
    }
    if let Some(result_spec) = &abi.call_plan.result {
        for location in &result_spec.locations {
            if let Some(MachineRegister::Aarch64V(vector_reg)) = location.direct_register() {
                dead &= !(1 << vector_reg);
            }
        }
    }
    let mut changed = false;
    let mut sites = ForeignSiteSet::default();
    for block in &mut fragment.blocks {
        let Some((return_row, rows)) = block.instructions.split_last_mut() else {
            continue;
        };
        if !matches!(return_row.control, Control::Return { .. })
            || return_row.bytes.as_slice() != 0xd65f_03c0u32.to_le_bytes()
            || rows.len() < 7
        {
            continue;
        }
        sites.populate_from_rows(rows);
        if !sites.is_empty() {
            continue;
        }
        for row_index in 0..rows.len() {
            let Some(fixup) = rows[row_index].image_address_fixup.as_ref() else {
                continue;
            };
            let machine_code::ImageAddressFields::Aarch64PageAddress {
                page_patch_offset,
                page_offset_patch_offset,
            } = fixup.fields
            else {
                continue;
            };
            if page_patch_offset != rows[row_index].offset
                || page_offset_patch_offset != rows[row_index].offset.saturating_add(4)
                || rows[row_index].bytes.len() != 8
                || rows[row_index].branch.is_some()
                || !matches!(rows[row_index].control, Control::None)
                || rows[row_index].internal_machine_fixup.is_some()
                || rows[row_index].normalized_foreign_call_fixup.is_some()
                || rows[row_index]
                    .alternative
                    .family
                    .is_external_effect_barrier()
            {
                continue;
            }
            let (owner, operation, place) = match fixup.reference {
                Ref::ByteLiteral { operation, place } => (fragment.machine, operation, place),
                Ref::InlinedByteLiteral {
                    owner,
                    operation,
                    place,
                } => (owner, operation, place),
                Ref::PrivateFunction { .. }
                | Ref::NativeCodeLayout { .. }
                | Ref::RetainedEntryStorageStart
                | Ref::MachineDescriptor { .. } => continue,
            };
            let Some(literal) = contracts
                .publication()
                .function(owner)
                .and_then(|publication| publication.byte_literal(operation))
            else {
                continue;
            };
            if literal.place != place
                || literal.bytes.as_ref() != [0, 2, 4, 6, 8, 10, 12, 14, 1, 3, 5, 7, 9, 11, 13, 15]
            {
                continue;
            }
            let [adrp_bytes, add_bytes] = rows[row_index].bytes.as_chunks::<4>().0 else {
                continue;
            };
            let address_register = u32::from_le_bytes(*adrp_bytes) & 31;
            if address_register == 31
                || u32::from_le_bytes(*adrp_bytes) & 0x9f00_0000 != 0x9000_0000
                || u32::from_le_bytes(*add_bytes) & 0xffc0_03ff
                    != 0x9100_0000 | (address_register << 5) | address_register
            {
                continue;
            }
            let mut order = None;
            let mut words = Vec::new();
            let mut valid = true;
            for (entry_index, row) in rows.iter().enumerate().skip(row_index + 1) {
                if row.branch.is_some()
                    || !matches!(row.control, Control::None)
                    || row.internal_machine_fixup.is_some()
                    || row.image_address_fixup.is_some()
                    || row.normalized_foreign_call_fixup.is_some()
                    || row.alternative.family.is_external_effect_barrier()
                    || row.bytes.len() % 4 != 0
                {
                    valid = false;
                    break;
                }
                for &raw in row.bytes.as_chunks::<4>().0 {
                    let instruction_word = u32::from_le_bytes(raw);
                    if order.is_none() {
                        if instruction_word & !31 == 0x3dc0_0000 | (address_register << 5) {
                            order = Some(instruction_word & 31);
                            continue;
                        }
                        if instruction_word & 0xffff_fc00 == 0x9e67_0000
                            || instruction_word & 0xffff_fc00 == 0x4e18_1c00
                            || instruction_word & !31 == 0x6f00_e400
                        {
                            continue;
                        }
                        let decoded = decode_aarch64(instruction_word);
                        if decoded.is_barrier || decoded.writes & (1 << address_register) != 0 {
                            valid = false;
                            break;
                        }
                    } else if let Some((reads, writes)) = effects(instruction_word) {
                        words.push((
                            entry_index,
                            instruction_word,
                            reads,
                            writes,
                            row.bytes.len() == 4,
                        ));
                    } else {
                        valid = false;
                        break;
                    }
                }
                if !valid {
                    break;
                }
            }
            let Some(order) = order else { continue };
            if !valid {
                continue;
            }
            let stop = words
                .iter()
                .position(|entry| entry.3 & (1 << order) != 0)
                .unwrap_or(words.len());
            let mut live = !dead;
            let mut end = words.len();
            while end > 0 {
                if end >= 5
                    && end - 5 < stop
                    && words[end - 5..end].iter().all(|entry| entry.4)
                    && let Some(instruction_word) = pair(
                        std::array::from_fn(|offset| words[end - 5 + offset].1),
                        order,
                        live,
                    )
                {
                    for entry in &words[end - 5..end - 1] {
                        rows[entry.0].bytes.clear();
                    }
                    rows[words[end - 1].0].bytes = instruction_word.to_le_bytes().into();
                    let (reads, writes) = effects(instruction_word).unwrap();
                    live = (live & !writes) | reads;
                    changed = true;
                    end -= 5;
                } else {
                    end -= 1;
                    let entry = words[end];
                    live = (live & !entry.3) | entry.2;
                }
            }
        }
    }
    changed
}

#[cfg(test)]
mod tests {
    use super::pair;
    const SUM: [u32; 5] = [
        0x4e00_0231,
        0x4e00_0253,
        0x4ed3_3a32,
        0x4ed3_7a31,
        0x4e31_8651,
    ];
    #[test]
    fn ordered_pairwise_sum_preserves_source_order() {
        assert_eq!(pair(SUM, 0, 1 << 17), Some(0x4e32_be31));
    }
    #[test]
    fn decline_live_zip_wrong_permutation_or_clobbered_input() {
        assert!(pair(SUM, 0, 1 << 18).is_none());
        assert!(pair(SUM, 1, 0).is_none());
        let mut ops = SUM;
        ops[1] = 0x4e00_0233;
        assert!(pair(ops, 0, 0).is_none());
    }

    #[test]
    fn fold_requires_plain_ret_exact_page_fixup_and_no_barriers() {
        use super::fold;
        use crate::post_alloc_opt::tests::make_row;
        use calling_conventions::{CallSignature, CallingPolicy, evaluate_call_plan};
        use machine_code::{
            FunctionFragment, FunctionFragmentBlockSpan as Block,
            FunctionFragmentControlProvenance as Control, FunctionFragmentImageAddressFixup,
            ImageAddressFields,
        };
        use selected_instructions::{
            MachineAlternativeFamily, MachineAlternativeKey, SelectedBlockId,
            SelectedImageAddressReference, SelectedProgramContracts,
        };
        use semantic_vocabulary::{EdgeId, MachineId, OperationId, PlaceId};
        use std::sync::Arc;
        use target_vocabulary::{
            LegalizedFunctionAbi, NativeByteLiteral, NativeExecutionFacts, NativeExecutionRoots,
            NativeFunctionPublication, NativePublicationFacts,
        };

        let machine = MachineId::new(1).unwrap();
        let operation = OperationId::new(1).unwrap();
        let place = PlaceId::new(1).unwrap();
        let call_plan = evaluate_call_plan(
            CallingPolicy::Aapcs64,
            &CallSignature {
                parameters: Vec::new(),
                result: None,
            },
        )
        .unwrap();
        let abis = [LegalizedFunctionAbi {
            ordinary_entry: None,
            machine,
            call_plan,
            entry_scalar_codecs: std::sync::Arc::from([]),
            scalar_parameters: std::sync::Arc::from([]),
            structural_parameters: std::sync::Arc::from([]),
            scalar: None,
            mixed_structural_scalar: None,
            assembly_return: None,
            assembly_register_versions: std::sync::Arc::from([]),
            assembly_hardware_entry: None,
            assembly_verbatim: false,
        }];
        let publication = [NativeFunctionPublication {
            machine,
            operation_count: 1,
            sites: vec![(
                target_vocabulary::publication::PsiProvenance::Operation(operation),
                0,
            )],
            call_targets: Vec::new(),
            byte_literals: vec![NativeByteLiteral {
                operation,
                place,
                alignment: 16,
                bytes: Arc::from(
                    [0u8, 2, 4, 6, 8, 10, 12, 14, 1, 3, 5, 7, 9, 11, 13, 15].as_slice(),
                ),
            }],
        }];
        let summary = Arc::new(
            target_vocabulary::execution_facts::ReachableCallableInvocations {
                roots: vec![machine],
                reached_machines: vec![machine],
                invocations: Vec::new(),
                inputs: Vec::new(),
            },
        );
        let execution = NativeExecutionFacts::seal(
            NativeExecutionRoots {
                psi: terminal_psi::TerminalPsiIdentity {
                    vocabulary_marker: terminal_psi::VocabularyMarker::CURRENT,
                    program_fingerprint: terminal_psi::SemanticFingerprint::from_bytes([1; 32]),
                },
                optimization_unit: optimization_core::OptimizationUnitIdentity::from_bytes([2; 32]),
                work_schedule: semantic_vocabulary::WorkScheduleIdentity::new(1).unwrap(),
                selection: optimization_core::OptimizationSelectionIdentity::from_bytes([3; 32]),
                budget_per_pass: optimization_core::OptimizationWorkBudget::new(1, 1, 1, 1, 1)
                    .unwrap(),
                entry: machine,
            },
            summary,
            Vec::new(),
        )
        .unwrap();
        let contracts = SelectedProgramContracts::new(
            Default::default(),
            None,
            Arc::from(abis),
            NativePublicationFacts::seal(publication.into(), Default::default()).unwrap(),
            Some(execution),
        )
        .unwrap();

        let make_fragment = |ret_bytes: Vec<u8>,
                             fixup_page_offset: u64,
                             barrier_on_sum: bool|
         -> FunctionFragment {
            let mut addr_bytes = 0x9000_0001u32.to_le_bytes().to_vec(); // adrp x1, #0
            addr_bytes.extend_from_slice(&0x9100_0021u32.to_le_bytes()); // add x1, x1, #0
            let mut address_row = make_row(0, 0, addr_bytes, Control::None);
            address_row.image_address_fixup =
                Some(std::sync::Arc::new(FunctionFragmentImageAddressFixup {
                    reference: SelectedImageAddressReference::ByteLiteral { operation, place },
                    fields: ImageAddressFields::Aarch64PageAddress {
                        page_patch_offset: fixup_page_offset,
                        page_offset_patch_offset: fixup_page_offset + 4,
                    },
                }));
            let load_order = make_row(1, 8, 0x3dc0_0020u32.to_le_bytes().to_vec(), Control::None); // ldr q0, [x1]
            let mut rows = vec![address_row, load_order];
            for (idx, word) in SUM.iter().enumerate() {
                let mut row = make_row(
                    (idx + 2) as u32,
                    12 + 4 * idx as u64,
                    word.to_le_bytes().to_vec(),
                    Control::None,
                );
                if barrier_on_sum && idx == 4 {
                    row.alternative = MachineAlternativeKey {
                        family: MachineAlternativeFamily::HostedWriteByteI32,
                        variant: 0,
                    };
                }
                rows.push(row);
            }
            rows.push(make_row(
                7,
                32,
                ret_bytes,
                Control::Return {
                    psi_return_edge: EdgeId::new(1).unwrap(),
                },
            ));
            FunctionFragment {
                machine,
                attachment: None,
                provenance: Default::default(),
                byte_count: 0,
                bytes: Vec::new(),
                blocks: vec![Block {
                    block: SelectedBlockId(0),
                    offset: 0,
                    byte_count: 0,
                    instructions: rows,
                }],
            }
        };

        let plain_ret = 0xd65f_03c0u32.to_le_bytes().to_vec();
        let mut positive = make_fragment(plain_ret.clone(), 0, false);
        assert!(fold(&mut positive, &contracts));
        assert_eq!(
            positive.blocks[0].instructions[6].bytes,
            0x4e32_be31u32.to_le_bytes().to_vec()
        );

        // Spliced epilogue before `ret` must decline folding.
        let mut epilogue_ret = 0x9100_43ffu32.to_le_bytes().to_vec();
        epilogue_ret.extend_from_slice(&plain_ret);
        let mut bad_ret = make_fragment(epilogue_ret, 0, false);
        assert!(!fold(&mut bad_ret, &contracts));

        // Mismatched page fixup offset must decline folding.
        let mut bad_fixup = make_fragment(plain_ret.clone(), 4, false);
        assert!(!fold(&mut bad_fixup, &contracts));

        // External-effect barrier in the candidate sequence must decline folding.
        let mut bad_barrier = make_fragment(plain_ret, 0, true);
        assert!(!fold(&mut bad_barrier, &contracts));
    }
}
