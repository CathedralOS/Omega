//! Collapse even/odd byte permutations, ZIP1/ZIP2 and wrapping ADD to
//! a pairwise byte addition. Require the exact immutable index vector,
//! and prove no intervening use or live-out of any removed temporary.
use crate::post_alloc_opt::{ForeignSiteSet, aarch64::decode::decode_aarch64};
use calling_conventions::MachineRegister;
use machine_code::{FunctionFragment, FunctionFragmentControlProvenance as Control};
use selected_instructions::{SelectedImageAddressReference as Ref, SelectedProgramContracts};

fn pair([x, y, lo, hi, sum]: [u32; 5], order: u32, live: u32) -> Option<u32> {
    let d = |w: u32| w & 31;
    let n = |w: u32| (w >> 5) & 31;
    let m = |w: u32| (w >> 16) & 31;
    let op = |w: u32| w & 0xffe0_fc00;
    if op(x) != 0x4e00_0000
        || op(y) != 0x4e00_0000
        || m(x) != order
        || m(y) != order
        || d(x) == order
        || d(x) == n(y)
        || d(x) == d(y)
        || op(lo) != 0x4ec0_3800
        || op(hi) != 0x4ec0_7800
        || n(lo) != d(x)
        || m(lo) != d(y)
        || n(hi) != d(x)
        || m(hi) != d(y)
        || d(lo) == d(x)
        || d(lo) == d(y)
        || d(lo) == d(hi)
        || op(sum) != 0x4e20_8400
        || !((n(sum) == d(lo) && m(sum) == d(hi)) || (n(sum) == d(hi) && m(sum) == d(lo)))
    {
        return None;
    }
    let temps = [x, y, lo, hi]
        .iter()
        .fold(0u32, |mask, &w| mask | (1 << d(w)));
    if temps & live & !(1 << d(sum)) != 0 {
        return None;
    }
    Some(0x4e20_bc00 | (n(y) << 16) | (n(x) << 5) | d(sum))
}
fn effects(w: u32) -> Option<(u32, u32)> {
    let a = 1u32 << ((w >> 5) & 31);
    let z = 1u32 << ((w >> 16) & 31);
    let d = 1u32 << (w & 31);
    if matches!(
        w & 0xffe0_fc00,
        0x4e00_0000
            | 0x4ec0_3800
            | 0x4ec0_7800
            | 0x4e20_8400
            | 0x4e20_bc00
            | 0x4e20_1c00
            | 0x4e60_1c00
            | 0x6e20_8c00
    ) {
        return Some((a | z, d));
    }
    if w & 0xffff_fc00 == 0x9e66_0000 {
        return Some((a, 0));
    }
    let u = decode_aarch64(w);
    (!u.is_barrier && (u.reads | u.writes) >> 32 == 0).then_some((0, 0))
}
pub(in crate::post_alloc_opt) fn fold(
    f: &mut FunctionFragment,
    c: &SelectedProgramContracts,
) -> bool {
    let Some(abi) = c.function_abi(f.machine) else {
        return false;
    };
    if !abi.call_plan.policy.is_aapcs64()
        || abi.assembly_return.is_some()
        || abi.assembly_hardware_entry.is_some()
        || !abi.assembly_register_versions.is_empty()
    {
        return false;
    }
    let mut dead = 0u32;
    for &r in abi.call_plan.ordinary_clobbers.as_slice() {
        if let MachineRegister::Aarch64V(v @ (0..=7 | 16..=31)) = r {
            dead |= 1 << v;
        }
    }
    if let Some(res) = &abi.call_plan.result {
        for loc in &res.locations {
            if let Some(MachineRegister::Aarch64V(v)) = loc.direct_register() {
                dead &= !(1 << v);
            }
        }
    }
    let mut changed = false;
    let mut sites = ForeignSiteSet::default();
    for b in &mut f.blocks {
        let Some((ret, rows)) = b.instructions.split_last_mut() else {
            continue;
        };
        if !matches!(ret.control, Control::Return { .. })
            || ret.bytes.as_slice() != 0xd65f_03c0u32.to_le_bytes()
            || rows.len() < 7
        {
            continue;
        }
        sites.populate_from_rows(rows);
        if !sites.is_empty() {
            continue;
        }
        for i in 0..rows.len() {
            let Some(fix) = rows[i].image_address_fixup.as_ref() else {
                continue;
            };
            let machine_code::ImageAddressFields::Aarch64PageAddress {
                page_patch_offset,
                page_offset_patch_offset,
            } = fix.fields
            else {
                continue;
            };
            if page_patch_offset != rows[i].offset
                || page_offset_patch_offset != rows[i].offset.saturating_add(4)
                || rows[i].bytes.len() != 8
                || rows[i].branch.is_some()
                || !matches!(rows[i].control, Control::None)
                || rows[i].internal_machine_fixup.is_some()
                || rows[i].normalized_foreign_call_fixup.is_some()
                || rows[i].alternative.family.is_external_effect_barrier()
            {
                continue;
            }
            let (owner, operation, place) = match fix.reference {
                Ref::ByteLiteral { operation, place } => (f.machine, operation, place),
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
            let Some(lit) = c
                .publication()
                .function(owner)
                .and_then(|p| p.byte_literal(operation))
            else {
                continue;
            };
            if lit.place != place
                || lit.bytes.as_ref() != [0, 2, 4, 6, 8, 10, 12, 14, 1, 3, 5, 7, 9, 11, 13, 15]
            {
                continue;
            }
            let [a, z] = rows[i].bytes.as_chunks::<4>().0 else {
                continue;
            };
            let addr = u32::from_le_bytes(*a) & 31;
            if addr == 31
                || u32::from_le_bytes(*a) & 0x9f00_0000 != 0x9000_0000
                || u32::from_le_bytes(*z) & 0xffc0_03ff != 0x9100_0000 | (addr << 5) | addr
            {
                continue;
            }
            let mut order = None;
            let mut words = Vec::new();
            let mut valid = true;
            for (k, r) in rows.iter().enumerate().skip(i + 1) {
                if r.branch.is_some()
                    || !matches!(r.control, Control::None)
                    || r.internal_machine_fixup.is_some()
                    || r.image_address_fixup.is_some()
                    || r.normalized_foreign_call_fixup.is_some()
                    || r.alternative.family.is_external_effect_barrier()
                    || r.bytes.len() % 4 != 0
                {
                    valid = false;
                    break;
                }
                for &raw in r.bytes.as_chunks::<4>().0 {
                    let w = u32::from_le_bytes(raw);
                    if order.is_none() {
                        if w & !31 == 0x3dc0_0000 | (addr << 5) {
                            order = Some(w & 31);
                            continue;
                        }
                        if w & 0xffff_fc00 == 0x9e67_0000
                            || w & 0xffff_fc00 == 0x4e18_1c00
                            || w & !31 == 0x6f00_e400
                        {
                            continue;
                        }
                        let dec = decode_aarch64(w);
                        if dec.is_barrier || dec.writes & (1 << addr) != 0 {
                            valid = false;
                            break;
                        }
                    } else if let Some((reads, writes)) = effects(w) {
                        words.push((k, w, reads, writes, r.bytes.len() == 4));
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
                .position(|t| t.3 & (1 << order) != 0)
                .unwrap_or(words.len());
            let mut live = !dead;
            let mut end = words.len();
            while end > 0 {
                if end >= 5
                    && end - 5 < stop
                    && words[end - 5..end].iter().all(|t| t.4)
                    && let Some(w) =
                        pair(std::array::from_fn(|j| words[end - 5 + j].1), order, live)
                {
                    for t in &words[end - 5..end - 1] {
                        rows[t.0].bytes.clear();
                    }
                    rows[words[end - 1].0].bytes = w.to_le_bytes().into();
                    let (r, d) = effects(w).unwrap();
                    live = (live & !d) | r;
                    changed = true;
                    end -= 5;
                } else {
                    end -= 1;
                    let t = words[end];
                    live = (live & !t.3) | t.2;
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
            entry_scalar_codecs: Vec::new(),
            scalar_parameters: Vec::new(),
            structural_parameters: Vec::new(),
            scalar: None,
            mixed_structural_scalar: None,
            assembly_return: None,
            assembly_register_versions: Vec::new(),
            assembly_hardware_entry: None,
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
            let mut addr_row = make_row(0, 0, addr_bytes, Control::None);
            addr_row.image_address_fixup = Some(Box::new(FunctionFragmentImageAddressFixup {
                reference: SelectedImageAddressReference::ByteLiteral { operation, place },
                fields: ImageAddressFields::Aarch64PageAddress {
                    page_patch_offset: fixup_page_offset,
                    page_offset_patch_offset: fixup_page_offset + 4,
                },
            }));
            let load_order = make_row(1, 8, 0x3dc0_0020u32.to_le_bytes().to_vec(), Control::None); // ldr q0, [x1]
            let mut rows = vec![addr_row, load_order];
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
