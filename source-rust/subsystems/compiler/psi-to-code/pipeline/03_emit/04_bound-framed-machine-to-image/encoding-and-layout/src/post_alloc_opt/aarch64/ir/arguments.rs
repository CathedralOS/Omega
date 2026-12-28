// Reschedules AArch64 tail-call argument move suffixes to eliminate disposable
// scratch copies while keeping cycles and ABI inputs intact.
//
// Direct tail calls have no caller continuation, so a scratch copy can
// disappear only if the callee ABI permits clobbering it and takes no input
// there. We recover the parallel assignment from a suffix of moves, then emit
// each destination after the last use of its old value, leaving cycles untouched
// because the scratch register may be breaking the cycle.

use crate::post_alloc_opt::aarch64::decode::read_u32_le;
use crate::post_alloc_opt::{ForeignSiteSet, has_instruction_boundary};
use calling_conventions::{CallPlan, MachineRegister};
use machine_code::{
    FunctionFragment, FunctionFragmentControlProvenance as Control,
    FunctionFragmentInstructionSpan as Row,
};
use selected_instructions::{SelectedCallTarget, SelectedProgramContracts};

pub(in crate::post_alloc_opt) fn shorten_tail_copies(
    fragment: &mut FunctionFragment,
    contracts: &SelectedProgramContracts,
) -> bool {
    let mut changed = false;
    let mut foreign_sites = ForeignSiteSet::default();
    for block in &mut fragment.blocks {
        let Some((tail, body)) = block.instructions.split_last_mut() else {
            continue;
        };
        let Control::TailCall {
            target: SelectedCallTarget::Machine(machine),
            ..
        } = tail.control
        else {
            continue;
        };
        let Some(abi) = contracts.function_abi(machine) else {
            continue;
        };
        if abi.assembly_verbatim
            || abi.assembly_return.is_some()
            || abi.assembly_hardware_entry.is_some()
            || !abi.assembly_register_versions.is_empty()
            || !abi.call_plan.policy.is_aapcs64()
        {
            continue;
        }
        if body.len() < 2 {
            continue;
        }
        foreign_sites.populate_from_rows(body);
        let count = body
            .iter()
            .rev()
            .take_while(|row| {
                !has_instruction_boundary(row, &foreign_sites)
                    && (row.bytes.is_empty() || copy(row).is_some())
            })
            .count();
        if count >= 2 {
            let start = body.len() - count;
            changed |= reschedule(&mut body[start..], disposable(&abi.call_plan));
        }
    }
    changed
}

pub(in crate::post_alloc_opt) fn return_scratch(plan: &CallPlan) -> u32 {
    if !plan.policy.is_aapcs64() {
        return 0;
    }
    let mut scratch = 0;
    for &register in plan.ordinary_clobbers.as_slice() {
        if let MachineRegister::Aarch64X(number @ 0..=17) = register {
            scratch |= 1 << number;
        }
    }
    if let Some(placement) = &plan.result {
        for location in &placement.locations {
            if let Some(MachineRegister::Aarch64X(number)) = location.direct_register() {
                scratch &= !(1 << number);
            }
        }
    }
    scratch
}

fn disposable(plan: &CallPlan) -> u32 {
    let mut scratch = return_scratch(plan);
    // Also protect private extended-register inputs.
    for placement in &plan.parameters {
        for location in &placement.locations {
            if let Some(MachineRegister::Aarch64X(number)) = location.direct_register() {
                scratch &= !(1 << number);
            }
        }
    }
    scratch
}

const ZERO: usize = 31;
const MOV: u32 = 0xaa00_03e0;
const MOV_ZERO: u32 = 0xd280_0000;

fn copy(row: &Row) -> Option<(usize, usize)> {
    let word = read_u32_le(&row.bytes)?;
    let destination = (word & 31) as usize;
    if destination == ZERO {
        return None;
    }
    let source = if word & 0xffe0_ffe0 == MOV {
        ((word >> 16) & 31) as usize
    } else if word & !31 == MOV_ZERO {
        ZERO
    } else {
        return None;
    };
    Some((destination, source))
}

fn reschedule(rows: &mut [Row], scratch: u32) -> bool {
    let mut origin: [usize; 32] = std::array::from_fn(|index| index);
    let mut pending = 0u32;
    // Copies coalesced by allocation can have zero-width evidence. Leave
    // those slots empty when writing the scheduled instructions.
    let mut original_length = 0;
    for row in rows.iter().filter(|row| !row.bytes.is_empty()) {
        original_length += 1;
        let Some((destination, source)) = copy(row) else {
            return false;
        };
        origin[destination] = origin[source];
        pending |= 1 << destination;
    }
    if original_length < 2 {
        return false;
    }
    pending &= !scratch;
    let mut uses = [0u8; 32];
    let mut blocked = 0u32;
    let mut scan = pending;
    while scan != 0 {
        let destination = scan.trailing_zeros() as usize;
        scan &= scan - 1;
        let source = origin[destination];
        if source == destination {
            pending &= !(1 << destination);
        } else {
            uses[source] += 1;
            blocked |= 1 << source;
        }
    }
    let mut ready = pending & !blocked;
    let mut schedule = [0u32; 31];
    let mut length = 0;
    while ready != 0 {
        let destination = ready.trailing_zeros() as usize;
        let source = origin[destination];
        ready &= ready - 1;
        pending &= !(1 << destination);
        schedule[length] = if source == ZERO {
            MOV_ZERO
        } else {
            MOV | ((source as u32) << 16)
        } | destination as u32;
        length += 1;
        uses[source] -= 1;
        if uses[source] == 0 {
            ready |= pending & (1 << source);
        }
    }
    if pending != 0 || length >= original_length {
        return false;
    }
    for (index, row) in rows
        .iter_mut()
        .filter(|row| !row.bytes.is_empty())
        .enumerate()
    {
        if index < length {
            row.bytes.copy_from_slice(&schedule[index].to_le_bytes());
        } else {
            row.bytes.clear();
        }
    }
    true
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::post_alloc_opt::tests::make_row;

    fn copies(moves: &[(u32, u32)]) -> Vec<Row> {
        moves
            .iter()
            .enumerate()
            .map(|(index, &(destination, source))| {
                let word = if source == 31 {
                    MOV_ZERO
                } else {
                    MOV | (source << 16)
                } | destination;
                make_row(
                    index as u32,
                    4 * index as u64,
                    word.to_le_bytes().to_vec(),
                    Control::None,
                )
            })
            .collect()
    }

    #[test]
    fn protect_hidden_result_and_extended_parameter_registers() {
        use calling_conventions::{
            CallSignature, CallingPolicy, ValueShape, evaluate_call_plan,
            evaluate_direct_only_call_plan,
        };
        let argument = ValueShape::integer(8, 8);
        let indirect = evaluate_call_plan(
            CallingPolicy::Aapcs64,
            &CallSignature {
                parameters: vec![argument],
                result: Some(ValueShape::integer(32, 16)),
            },
        )
        .unwrap();
        assert_eq!(disposable(&indirect) & (1 | 1 << 8), 0);
        assert_ne!(disposable(&indirect) & (1 << 6), 0);
        let extended = evaluate_direct_only_call_plan(
            CallingPolicy::DarwinAapcs64,
            &CallSignature {
                parameters: vec![argument; 9],
                result: None,
            },
        )
        .unwrap();
        assert_eq!(disposable(&extended) & (1 << 9), 0);
    }

    #[test]
    fn leave_coalesced_copy_evidence_empty() {
        let mut rows = copies(&[(6, 1), (3, 3), (1, 31), (2, 6)]);
        rows[1].bytes.clear();
        assert!(reschedule(&mut rows, 1 << 6));
        assert!(rows[1].bytes.is_empty());
        assert_eq!(
            rows.iter().filter_map(copy).collect::<Vec<_>>(),
            [(2, 1), (1, 31)]
        );
        assert!(!reschedule(&mut rows, 1 << 6));
    }

    #[test]
    fn shift_arguments_before_materializing_the_new_first_argument() {
        let mut rows = copies(&[
            (6, 1),
            (7, 2),
            (8, 3),
            (5, 4),
            (1, 31),
            (2, 6),
            (3, 7),
            (4, 8),
        ]);
        assert!(reschedule(&mut rows, 0b111 << 6));
        assert_eq!(
            rows.iter().filter_map(copy).collect::<Vec<_>>(),
            [(5, 4), (4, 3), (3, 2), (2, 1), (1, 31)]
        );
    }

    #[test]
    fn preserve_live_outputs_and_scratch_that_breaks_cycles() {
        let mut live = copies(&[(6, 1), (1, 31), (2, 6)]);
        assert!(!reschedule(&mut live, 0));
        let mut swap = copies(&[(6, 1), (1, 2), (2, 6)]);
        let original = swap.clone();
        assert!(!reschedule(&mut swap, 1 << 6));
        assert_eq!(swap, original);
        let mut fanout = copies(&[(6, 1), (1, 31), (2, 6), (3, 6)]);
        assert!(reschedule(&mut fanout, 1 << 6));
        assert_eq!(
            fanout.iter().filter_map(copy).collect::<Vec<_>>(),
            [(2, 1), (3, 1), (1, 31)]
        );
    }
}
