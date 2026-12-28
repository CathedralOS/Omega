// End-to-end integration tests (Psi + native execution and compile-time
// negative twins) for Phase 5B bulk core memory operations in
// `core/memory/resident.omg`:
// - Standalone Architectural Litmus Test: custom bump arena + growable
//   collection built purely on `Region` + `Resident` + `EachAt` with zero
//   imports from `omega::allocation` and no `Extent`/`Run`.
// - Modular alignment congruence (`(base + k * stride) % align == 0`) and
//   divisor refinement (`% 8 == 0 => % 4 == 0`) discharged automatically by
//   `ProofRule::IntegerMathRemainderZero` without runtime checks.
// - `borrow_slice[_in]`, `borrow_slice_mut[_in]` (both `@[T]` and `@[u8]`),
//   `adopt_zeroed`, `zero_initialize[_in]`, `retire_plain`, `relocate[_in]`,
//   non-power-of-two stride tail slack (`4096 = 170 * 24 + 16`), and
//   fail-closed negative twins for `Unmapped`, `ReadOnly`, `UnknownFill`,
//   `Pinned`, linear/`address` types, and misalignment.

use crate::program;

fn assert_accepted_machine(source: &str, machine: &str) {
    let (output, report) = program::invoke(source, &["psi", "inspect", "--machine", machine]);
    assert!(
        output.status.success(),
        "expected machine `{machine}` to be accepted, got:\n{report}"
    );
}

fn assert_rejected(source: &str) {
    let (output, report) = program::invoke(source, &["psi", "inspect", "--machine", "bad"]);
    assert!(
        !output.status.success(),
        "expected machine `bad` to be rejected, got:\n{report}"
    );
    assert!(
        !report.contains("entry specialization was not lowered")
            && !report.contains("UndeclaredIdentifier")
            && !report.contains("expected identifier")
            && !report.contains("expected `:` after data field"),
        "negative twin failed for setup/syntax error instead of semantic rejection:\n{report}"
    );
}

#[test]
fn architectural_litmus_custom_arena_and_growable_collection_run_natively_and_in_psi() {
    let source = r#"
use {omega}/language/core/memory/each.omg as each;
use {omega}/language/core/memory/region.omg as region;
use {omega}/language/core/memory/resident.omg as resident;

data Pair {
    left: u64;
    right: u64;
}

data Empty {}

data VecRunResult<buf_a: address, buf_b: address> [linear] {
    vac_a [erased]: |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::UnknownFill, buf_a, 64u64>
        in |region|::Region::Backed & |region|::Region::Vacant;
    vac_b [erased]: |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::UnknownFill, buf_b, 128u64>
        in |region|::Region::Backed & |region|::Region::Vacant;
    sum: u64;
}

data ScratchRunResult<scratch: address> [linear] {
    vac [erased]: |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::UnknownFill, scratch, 64u64>
        in |region|::Region::Backed & |region|::Region::Vacant;
    sum: u64;
}

machine sum_pairs<base: address, count: u64>(
    runtime_base: address,
    runtime_count: u64,
    residents: @|each|::EachAt<
        |region|::ActiveVirtual,
        |resident|::Resident<|region|::ActiveVirtual, |region|::Access::ReadWrite, Pair, base>
            in |resident|::Resident::Live<|resident|::Movable>,
        base,
        16u64,
        0u64,
        count
    > in |each|::EachAt::Custody
) -> u64
    requires runtime_base == base, runtime_count == count, embed(base) % 8 == 0
    reaches none {
    let slice: @[Pair] = |resident|::borrow_slice::<|region|::Access::ReadWrite, |resident|::Movable, Pair, base, 16u64, count>(
        runtime_base,
        runtime_count,
        residents
    );
    sum_pair_loop(slice, 0u64, 0u64)
}

machine sum_pair_loop(
    slice: @[Pair],
    index: u64,
    acc: u64
) -> u64
    requires index <= slice.length
    reaches none
    terminates by slice.length - index {
    transition index == slice.length {
        true -> acc,
        false -> sum_pair_loop_advance(slice, index, acc)
    }

    machine sum_pair_loop_advance(slice: @[Pair], index: u64, acc: u64) -> u64
    requires index <= slice.length
    reaches none
    terminates by slice.length - index
        requires index != slice.length {
            let next: u64 = acc +% slice[index].left +% slice[index].right;
            sum_pair_loop(slice, index + 1u64, next)
        }
}

machine update_second_pair<base: address, count: u64>(
    runtime_base: address,
    runtime_count: u64,
    residents: @mutable |each|::EachAt<
        |region|::ActiveVirtual,
        |resident|::Resident<|region|::ActiveVirtual, |region|::Access::ReadWrite, Pair, base>
            in |resident|::Resident::Live<|resident|::Movable>,
        base,
        16u64,
        0u64,
        count
    > in |each|::EachAt::Custody,
    new_left: u64
)
    requires runtime_base == base, runtime_count == count, count >= 2u64, embed(base) % 8 == 0
    reaches none {
    let slice_mut: @mutable [Pair] = |resident|::borrow_slice_mut::<Pair, base, 16u64, count>(
        runtime_base,
        runtime_count,
        residents
    );
    slice_mut[1u64].left = new_left;
}

machine run_custom_vec_litmus<buf_a_addr: address, buf_b_addr: address>(
    runtime_a: address,
    runtime_b: address,
    buf_a: |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::UnknownFill, buf_a_addr, 64u64>
        in |region|::Region::Backed & |region|::Region::Vacant,
    buf_b: |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::UnknownFill, buf_b_addr, 128u64>
        in |region|::Region::Backed & |region|::Region::Vacant
) -> VecRunResult<buf_a_addr, buf_b_addr>
    requires runtime_a == buf_a_addr, runtime_b == buf_b_addr, embed(buf_a_addr) % 8 == 0, embed(buf_b_addr) % 8 == 0, |region|::no_wrap(buf_a_addr, 64u64), |region|::no_wrap(buf_b_addr, 128u64)
    reaches none {
    // 1. Push two Pairs into buf_a using single-cell `initialize` + `EachAt::merge`.
    let slot1_a: address = runtime_a + 16u64;
    let tail_a: address = runtime_a + 32u64;
    let pa1: |region|::VacantRegionParts<
        |region|::ActiveVirtual,
        |region|::Access::ReadWrite,
        |region|::UnknownFill,
        buf_a_addr,
        16u64,
        slot1_a,
        48u64
    > = |region|::split_vacant::<
        |region|::ActiveVirtual,
        |region|::Access::ReadWrite,
        |region|::UnknownFill,
        buf_a_addr,
        64u64,
        16u64,
        slot1_a,
        48u64
    >(move buf_a);
    let { left as slot0_reg, right as rem_48 } = pa1;

    let pa2: |region|::VacantRegionParts<
        |region|::ActiveVirtual,
        |region|::Access::ReadWrite,
        |region|::UnknownFill,
        slot1_a,
        16u64,
        tail_a,
        32u64
    > = |region|::split_vacant::<
        |region|::ActiveVirtual,
        |region|::Access::ReadWrite,
        |region|::UnknownFill,
        slot1_a,
        48u64,
        16u64,
        tail_a,
        32u64
    >(move rem_48);
    let { left as slot1_reg, right as buf_a_spare } = pa2;

    let r0: |resident|::Resident<|region|::ActiveVirtual, |region|::Access::ReadWrite, Pair, buf_a_addr>
        in |resident|::Resident::Live<|resident|::Movable> =
        |resident|::initialize::<|region|::UnknownFill, Pair, buf_a_addr, 16u64>(
            runtime_a,
            move slot0_reg,
            Pair { left: 10u64, right: 20u64 }
        );
    let r1: |resident|::Resident<|region|::ActiveVirtual, |region|::Access::ReadWrite, Pair, slot1_a>
        in |resident|::Resident::Live<|resident|::Movable> =
        |resident|::initialize::<|region|::UnknownFill, Pair, slot1_a, 16u64>(
            slot1_a,
            move slot1_reg,
            Pair { left: 30u64, right: 40u64 }
        );

    let e0: |each|::EachAt<
        |region|::ActiveVirtual,
        |resident|::Resident<|region|::ActiveVirtual, |region|::Access::ReadWrite, Pair, buf_a_addr>
            in |resident|::Resident::Live<|resident|::Movable>,
        buf_a_addr,
        16u64,
        0u64,
        1u64
    > in |each|::EachAt::Custody = |each|::from_one_at::<
        |region|::ActiveVirtual,
        |resident|::Resident<|region|::ActiveVirtual, |region|::Access::ReadWrite, Pair, buf_a_addr>
            in |resident|::Resident::Live<|resident|::Movable>,
        |resident|::Resident<|region|::ActiveVirtual, |region|::Access::ReadWrite, Pair, buf_a_addr>
            in |resident|::Resident::Live<|resident|::Movable>,
        buf_a_addr,
        16u64,
        0u64,
        1u64
    >(move r0);
    let e1: |each|::EachAt<
        |region|::ActiveVirtual,
        |resident|::Resident<|region|::ActiveVirtual, |region|::Access::ReadWrite, Pair, buf_a_addr>
            in |resident|::Resident::Live<|resident|::Movable>,
        buf_a_addr,
        16u64,
        1u64,
        2u64
    > in |each|::EachAt::Custody = |each|::from_one_at::<
        |region|::ActiveVirtual,
        |resident|::Resident<|region|::ActiveVirtual, |region|::Access::ReadWrite, Pair, buf_a_addr>
            in |resident|::Resident::Live<|resident|::Movable>,
        |resident|::Resident<|region|::ActiveVirtual, |region|::Access::ReadWrite, Pair, slot1_a>
            in |resident|::Resident::Live<|resident|::Movable>,
        buf_a_addr,
        16u64,
        1u64,
        2u64
    >(move r1);
    mutable vec_a: |each|::EachAt<
        |region|::ActiveVirtual,
        |resident|::Resident<|region|::ActiveVirtual, |region|::Access::ReadWrite, Pair, buf_a_addr>
            in |resident|::Resident::Live<|resident|::Movable>,
        buf_a_addr,
        16u64,
        0u64,
        2u64
    > in |each|::EachAt::Custody = |each|::merge_at::<
        |region|::ActiveVirtual,
        |resident|::Resident<|region|::ActiveVirtual, |region|::Access::ReadWrite, Pair, buf_a_addr>
            in |resident|::Resident::Live<|resident|::Movable>,
        buf_a_addr,
        16u64,
        0u64,
        1u64,
        1u64,
        2u64,
        0u64,
        2u64
    >(move e0, move e1);

    // 2. Borrow slice shared (10+20+30+40 = 100), then mutate slot 1.left -> 99.
    let sum_initial: u64 = sum_pairs::<buf_a_addr, 2u64>(runtime_a, 2u64, @vec_a);
    update_second_pair::<buf_a_addr, 2u64>(runtime_a, 2u64, @mutable vec_a, 99u64);

    // 3. Grow Vec: relocate 2 live Pairs from buf_a into buf_b, then push a 3rd Pair.
    let slot2_b: address = runtime_b + 32u64;
    let tail_b: address = runtime_b + 48u64;
    let pb1: |region|::VacantRegionParts<
        |region|::ActiveVirtual,
        |region|::Access::ReadWrite,
        |region|::UnknownFill,
        buf_b_addr,
        32u64,
        slot2_b,
        96u64
    > = |region|::split_vacant::<
        |region|::ActiveVirtual,
        |region|::Access::ReadWrite,
        |region|::UnknownFill,
        buf_b_addr,
        128u64,
        32u64,
        slot2_b,
        96u64
    >(move buf_b);
    let { left as dst_32, right as rem_96 } = pb1;

    let pb2: |region|::VacantRegionParts<
        |region|::ActiveVirtual,
        |region|::Access::ReadWrite,
        |region|::UnknownFill,
        slot2_b,
        16u64,
        tail_b,
        80u64
    > = |region|::split_vacant::<
        |region|::ActiveVirtual,
        |region|::Access::ReadWrite,
        |region|::UnknownFill,
        slot2_b,
        96u64,
        16u64,
        tail_b,
        80u64
    >(move rem_96);
    let { left as slot2_reg, right as buf_b_spare } = pb2;

    let moved_vec: |resident|::Relocated<
        |region|::ActiveVirtual,
        |region|::Access::ReadWrite,
        |region|::ActiveVirtual,
        Pair,
        buf_a_addr,
        buf_b_addr,
        16u64,
        2u64,
        32u64
    > = |resident|::relocate::<
        |region|::Access::ReadWrite,
        |region|::UnknownFill,
        Pair,
        buf_a_addr,
        buf_b_addr,
        16u64,
        2u64,
        32u64
    >(runtime_a, runtime_b, 32u64, move vec_a, move dst_32);
    let { destination as vec_b_2, vacated_source as vacated_a_32 } = moved_vec;

    let r2: |resident|::Resident<|region|::ActiveVirtual, |region|::Access::ReadWrite, Pair, slot2_b>
        in |resident|::Resident::Live<|resident|::Movable> =
        |resident|::initialize::<|region|::UnknownFill, Pair, slot2_b, 16u64>(
            slot2_b,
            move slot2_reg,
            Pair { left: 50u64, right: 60u64 }
        );
    let e2: |each|::EachAt<
        |region|::ActiveVirtual,
        |resident|::Resident<|region|::ActiveVirtual, |region|::Access::ReadWrite, Pair, buf_b_addr>
            in |resident|::Resident::Live<|resident|::Movable>,
        buf_b_addr,
        16u64,
        2u64,
        3u64
    > in |each|::EachAt::Custody = |each|::from_one_at::<
        |region|::ActiveVirtual,
        |resident|::Resident<|region|::ActiveVirtual, |region|::Access::ReadWrite, Pair, buf_b_addr>
            in |resident|::Resident::Live<|resident|::Movable>,
        |resident|::Resident<|region|::ActiveVirtual, |region|::Access::ReadWrite, Pair, slot2_b>
            in |resident|::Resident::Live<|resident|::Movable>,
        buf_b_addr,
        16u64,
        2u64,
        3u64
    >(move r2);
    let vec_b_3: |each|::EachAt<
        |region|::ActiveVirtual,
        |resident|::Resident<|region|::ActiveVirtual, |region|::Access::ReadWrite, Pair, buf_b_addr>
            in |resident|::Resident::Live<|resident|::Movable>,
        buf_b_addr,
        16u64,
        0u64,
        3u64
    > in |each|::EachAt::Custody = |each|::merge_at::<
        |region|::ActiveVirtual,
        |resident|::Resident<|region|::ActiveVirtual, |region|::Access::ReadWrite, Pair, buf_b_addr>
            in |resident|::Resident::Live<|resident|::Movable>,
        buf_b_addr,
        16u64,
        0u64,
        2u64,
        2u64,
        3u64,
        0u64,
        3u64
    >(move vec_b_2, move e2);

    // Sum all 3 relocated + mutated + appended pairs: (10+20)+(99+40)+(50+60) = 279.
    let sum_grown: u64 = sum_pairs::<buf_b_addr, 3u64>(runtime_b, 3u64, @vec_b_3);

    // Pop slot 2 via split + into_one + move_out, and retire [0, 2) via O(1) retire_plain.
    let split_b: |each|::EachAtParts<
        |region|::ActiveVirtual,
        |resident|::Resident<|region|::ActiveVirtual, |region|::Access::ReadWrite, Pair, buf_b_addr>
            in |resident|::Resident::Live<|resident|::Movable>,
        buf_b_addr,
        16u64,
        0u64,
        2u64,
        3u64
    > = |each|::split_at::<
        |region|::ActiveVirtual,
        |resident|::Resident<|region|::ActiveVirtual, |region|::Access::ReadWrite, Pair, buf_b_addr>
            in |resident|::Resident::Live<|resident|::Movable>,
        buf_b_addr,
        16u64,
        0u64,
        3u64,
        2u64
    >(move vec_b_3);
    let { left as prefix_2, right as last_1 } = split_b;
    let popped_res: |resident|::Resident<|region|::ActiveVirtual, |region|::Access::ReadWrite, Pair, slot2_b>
        in |resident|::Resident::Live<|resident|::Movable> =
        |each|::into_one_at::<
            |region|::ActiveVirtual,
            |resident|::Resident<|region|::ActiveVirtual, |region|::Access::ReadWrite, Pair, buf_b_addr>
                in |resident|::Resident::Live<|resident|::Movable>,
            |resident|::Resident<|region|::ActiveVirtual, |region|::Access::ReadWrite, Pair, slot2_b>
                in |resident|::Resident::Live<|resident|::Movable>,
            buf_b_addr,
            16u64,
            2u64,
            3u64,
            2u64,
            slot2_b
        >(move last_1);
    let moved_last: |resident|::MovedOut<|region|::ActiveVirtual, Pair, slot2_b, 16u64> =
        |resident|::move_out::<Pair, slot2_b, 16u64>(slot2_b, move popped_res);
    let { value as popped_pair, vacated as vacated_slot2 } = moved_last;
    let popped_sum: u64 = popped_pair.left +% popped_pair.right;

    let vacated_b_32: |region|::Region<
        |region|::ActiveVirtual,
        |region|::Access::ReadWrite,
        |region|::UnknownFill,
        buf_b_addr,
        32u64
    > in |region|::Region::Backed & |region|::Region::Vacant =
        |resident|::retire_plain::<
            |region|::ActiveVirtual,
            |region|::Access::ReadWrite,
            |resident|::Movable,
            Pair,
            buf_b_addr,
            16u64,
            2u64,
            32u64
        >(move prefix_2);

    let merged_a: |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::UnknownFill, buf_a_addr, 64u64>
        in |region|::Region::Backed & |region|::Region::Vacant =
        |region|::merge_vacant::<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::UnknownFill, buf_a_addr, 32u64, tail_a, 32u64, buf_a_addr, 64u64>(
            move vacated_a_32,
            move buf_a_spare
        );
    let merged_b_48: |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::UnknownFill, buf_b_addr, 48u64>
        in |region|::Region::Backed & |region|::Region::Vacant =
        |region|::merge_vacant::<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::UnknownFill, buf_b_addr, 32u64, slot2_b, 16u64, buf_b_addr, 48u64>(
            move vacated_b_32,
            move vacated_slot2
        );
    let merged_b: |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::UnknownFill, buf_b_addr, 128u64>
        in |region|::Region::Backed & |region|::Region::Vacant =
        |region|::merge_vacant::<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::UnknownFill, buf_b_addr, 48u64, tail_b, 80u64, buf_b_addr, 128u64>(
            move merged_b_48,
            move buf_b_spare
        );

    VecRunResult::<buf_a_addr, buf_b_addr> {
        vac_a: move merged_a,
        vac_b: move merged_b,
        sum: sum_initial +% sum_grown +% popped_sum
    }
}

machine run_scratch_zero_init_litmus<scratch_addr: address>(
    runtime_scratch: address,
    scratch: |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::UnknownFill, scratch_addr, 64u64>
        in |region|::Region::Backed & |region|::Region::Vacant
) -> ScratchRunResult<scratch_addr>
    requires runtime_scratch == scratch_addr, embed(scratch_addr) % 8 == 0, |region|::no_wrap(scratch_addr, 64u64)
    reaches none {
    let bytes_addr: address = runtime_scratch + 16u64;
    let scratch_tail_addr: address = runtime_scratch + 24u64;
    let ps1: |region|::VacantRegionParts<
        |region|::ActiveVirtual,
        |region|::Access::ReadWrite,
        |region|::UnknownFill,
        scratch_addr,
        16u64,
        bytes_addr,
        48u64
    > = |region|::split_vacant::<
        |region|::ActiveVirtual,
        |region|::Access::ReadWrite,
        |region|::UnknownFill,
        scratch_addr,
        64u64,
        16u64,
        bytes_addr,
        48u64
    >(move scratch);
    let { left as u32_reg, right as rem_48_s } = ps1;

    let ps2: |region|::VacantRegionParts<
        |region|::ActiveVirtual,
        |region|::Access::ReadWrite,
        |region|::UnknownFill,
        bytes_addr,
        8u64,
        scratch_tail_addr,
        40u64
    > = |region|::split_vacant::<
        |region|::ActiveVirtual,
        |region|::Access::ReadWrite,
        |region|::UnknownFill,
        bytes_addr,
        48u64,
        8u64,
        scratch_tail_addr,
        40u64
    >(move rem_48_s);
    let { left as u8_reg, right as scratch_tail } = ps2;

    // Divisor refinement: `embed(scratch_addr) % 8 == 0 => embed(scratch_addr) % 4 == 0`.
    mutable u32_each: |each|::EachAt<
        |region|::ActiveVirtual,
        |resident|::Resident<|region|::ActiveVirtual, |region|::Access::ReadWrite, u32, scratch_addr>
            in |resident|::Resident::Live<|resident|::Movable>,
        scratch_addr,
        4u64,
        0u64,
        4u64
    > in |each|::EachAt::Custody = |resident|::zero_initialize::<
        |region|::UnknownFill,
        u32,
        scratch_addr,
        4u64,
        4u64,
        16u64
    >(runtime_scratch, 16u64, move u32_reg);
    let slice_u32: @mutable [u32] = |resident|::borrow_slice_mut::<u32, scratch_addr, 4u64, 4u64>(
        runtime_scratch,
        4u64,
        @mutable u32_each
    );
    let initial_zero: u64 = (slice_u32[0u64] as u64) +% (slice_u32[3u64] as u64);
    slice_u32[0u64] = 11u32;
    slice_u32[2u64] = 22u32;
    let u32_sum: u64 = initial_zero +% (slice_u32[0u64] as u64) +% (slice_u32[2u64] as u64);
    let vacated_u32: |region|::Region<
        |region|::ActiveVirtual,
        |region|::Access::ReadWrite,
        |region|::UnknownFill,
        scratch_addr,
        16u64
    > in |region|::Region::Backed & |region|::Region::Vacant =
        |resident|::retire_plain::<
            |region|::ActiveVirtual,
            |region|::Access::ReadWrite,
            |resident|::Movable,
            u32,
            scratch_addr,
            4u64,
            4u64,
            16u64
        >(move u32_each);

    mutable u8_each: |each|::EachAt<
        |region|::ActiveVirtual,
        |resident|::Resident<|region|::ActiveVirtual, |region|::Access::ReadWrite, u8, bytes_addr>
            in |resident|::Resident::Live<|resident|::Movable>,
        bytes_addr,
        1u64,
        0u64,
        8u64
    > in |each|::EachAt::Custody = |resident|::zero_initialize::<
        |region|::UnknownFill,
        u8,
        bytes_addr,
        1u64,
        8u64,
        8u64
    >(bytes_addr, 8u64, move u8_reg);
    let bytes_mut: @mutable [u8] = |resident|::borrow_slice_mut::<u8, bytes_addr, 1u64, 8u64>(
        bytes_addr,
        8u64,
        @mutable u8_each
    );
    bytes_mut[0u64] = 5u8;
    bytes_mut[7u64] = 9u8;
    let u8_sum: u64 = (bytes_mut[0u64] as u64) +% (bytes_mut[3u64] as u64) +% (bytes_mut[7u64] as u64);
    let vacated_u8: |region|::Region<
        |region|::ActiveVirtual,
        |region|::Access::ReadWrite,
        |region|::UnknownFill,
        bytes_addr,
        8u64
    > in |region|::Region::Backed & |region|::Region::Vacant =
        |resident|::retire_plain::<
            |region|::ActiveVirtual,
            |region|::Access::ReadWrite,
            |resident|::Movable,
            u8,
            bytes_addr,
            1u64,
            8u64,
            8u64
        >(move u8_each);

    let merged_s_24: |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::UnknownFill, scratch_addr, 24u64>
        in |region|::Region::Backed & |region|::Region::Vacant =
        |region|::merge_vacant::<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::UnknownFill, scratch_addr, 16u64, bytes_addr, 8u64, scratch_addr, 24u64>(
            move vacated_u32,
            move vacated_u8
        );
    let merged_s: |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::UnknownFill, scratch_addr, 64u64>
        in |region|::Region::Backed & |region|::Region::Vacant =
        |region|::merge_vacant::<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::UnknownFill, scratch_addr, 24u64, scratch_tail_addr, 40u64, scratch_addr, 64u64>(
            move merged_s_24,
            move scratch_tail
        );
    ScratchRunResult::<scratch_addr> {
        vac: move merged_s,
        sum: u32_sum +% u8_sum
    }
}

LitmusScope satisfies |resident|::StackRegionScope<256, Empty, u64> {
    machine run<base: address>(
        runtime_base: address,
        arena: |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::UnknownFill, base, 256u64>
            in |region|::Region::Backed & |region|::Region::Vacant,
        context: Empty
    ) -> |resident|::StackRegionReturn<base, 256u64, u64>
        requires runtime_base == base, embed(base) % 8 == 0
        reaches none {
        let buf_b_addr: address = runtime_base + 64u64;
        let scratch_addr: address = runtime_base + 192u64;
        let p1: |region|::VacantRegionParts<
            |region|::ActiveVirtual,
            |region|::Access::ReadWrite,
            |region|::UnknownFill,
            base,
            64u64,
            buf_b_addr,
            192u64
        > = |region|::split_vacant::<
            |region|::ActiveVirtual,
            |region|::Access::ReadWrite,
            |region|::UnknownFill,
            base,
            256u64,
            64u64,
            buf_b_addr,
            192u64
        >(move arena);
        let { left as buf_a, right as rest_192 } = p1;

        let p2: |region|::VacantRegionParts<
            |region|::ActiveVirtual,
            |region|::Access::ReadWrite,
            |region|::UnknownFill,
            buf_b_addr,
            128u64,
            scratch_addr,
            64u64
        > = |region|::split_vacant::<
            |region|::ActiveVirtual,
            |region|::Access::ReadWrite,
            |region|::UnknownFill,
            buf_b_addr,
            192u64,
            128u64,
            scratch_addr,
            64u64
        >(move rest_192);
        let { left as buf_b, right as scratch } = p2;

        let vec_res: VecRunResult<base, buf_b_addr> =
            run_custom_vec_litmus::<base, buf_b_addr>(runtime_base, buf_b_addr, move buf_a, move buf_b);
        let { vac_a, vac_b, sum as vec_sum } = vec_res;

        let scratch_res: ScratchRunResult<scratch_addr> =
            run_scratch_zero_init_litmus::<scratch_addr>(scratch_addr, move scratch);
        let { vac as vac_s, sum as scratch_sum } = scratch_res;

        let merged_192: |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::UnknownFill, buf_b_addr, 192u64>
            in |region|::Region::Backed & |region|::Region::Vacant =
            |region|::merge_vacant::<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::UnknownFill, buf_b_addr, 128u64, scratch_addr, 64u64, buf_b_addr, 192u64>(
                move vac_b,
                move vac_s
            );
        let merged_256: |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::UnknownFill, base, 256u64>
            in |region|::Region::Backed & |region|::Region::Vacant =
            |region|::merge_vacant::<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::UnknownFill, base, 64u64, buf_b_addr, 192u64, base, 256u64>(
                move vac_a,
                move merged_192
            );

        let {} = context;
        // (100 + 279 + 110) + (33 + 14) = 536
        |resident|::StackRegionReturn::<base, 256u64, u64> {
            region: move merged_256,
            output: vec_sum +% scratch_sum
        }
    }
}

machine main() crashes? Trap {
    mutable storage: [u64; 32] = [
        0u64, 0u64, 0u64, 0u64, 0u64, 0u64, 0u64, 0u64,
        0u64, 0u64, 0u64, 0u64, 0u64, 0u64, 0u64, 0u64,
        0u64, 0u64, 0u64, 0u64, 0u64, 0u64, 0u64, 0u64,
        0u64, 0u64, 0u64, 0u64, 0u64, 0u64, 0u64, 0u64
    ];
    let total: u64 = |resident|::with_stack_region::<32, 256, Empty, u64, LitmusScope>(
        @mutable storage,
        Empty {}
    );
    transition total == 536u64 {
        true -> {},
        false -> { crash Trap; },
    }
}
"#;
    program::assert_silent_return(source);
}

#[test]
fn adopt_zeroed_readonly_multi_space_relocate_and_tail_slack_compile_and_run() {
    let full_source = r#"
use {omega}/language/core/memory/each.omg as each;
use {omega}/language/core/memory/region.omg as region;
use {omega}/language/core/memory/resident.omg as resident;

data ForeignSpace {}

data Triple {
    first: u64;
    second: u64;
    third: u64;
}

data BothVacated<src: address, dst: address> [linear, erased] {
    src_reg [erased]: |region|::Region<ForeignSpace, |region|::Access::ReadOnly, |region|::UnknownFill, src, 32u64>
        in |region|::Region::Backed & |region|::Region::Vacant;
    dst_reg [erased]: |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::UnknownFill, dst, 32u64>
        in |region|::Region::Backed & |region|::Region::Vacant;
}

machine read_zeroed_readonly_and_relocate<src: address, dst: address>(
    runtime_src: address,
    runtime_dst: address,
    ro_zeroed: |region|::Region<ForeignSpace, |region|::Access::ReadOnly, |region|::ZeroFilled, src, 32u64>
        in |region|::Region::Backed & |region|::Region::Vacant,
    rw_dest: |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::UnknownFill, dst, 32u64>
        in |region|::Region::Backed & |region|::Region::Vacant,
    foreign_active: @|region|::ActiveAddressSpace<ForeignSpace> in |region|::ActiveAddressSpace::Active,
    local_active: @|region|::ActiveAddressSpace<|region|::ActiveVirtual> in |region|::ActiveAddressSpace::Active
) -> BothVacated<src, dst>
    requires runtime_src == src, runtime_dst == dst, embed(src) % 8 == 0, embed(dst) % 8 == 0, |region|::no_wrap(src, 32u64)
    reaches none {
    let adopted: |each|::EachAt<
        ForeignSpace,
        |resident|::Resident<ForeignSpace, |region|::Access::ReadOnly, u64, src>
            in |resident|::Resident::Live<|resident|::Movable>,
        src,
        8u64,
        0u64,
        4u64
    > in |each|::EachAt::Custody = |resident|::adopt_zeroed::<
        ForeignSpace,
        |region|::Access::ReadOnly,
        u64,
        src,
        8u64,
        4u64,
        32u64
    >(move ro_zeroed);

    let ro_slice: @[u64] = |resident|::borrow_slice_in::<
        ForeignSpace,
        |region|::Access::ReadOnly,
        |resident|::Movable,
        u64,
        src,
        8u64,
        4u64
    >(runtime_src, 4u64, @adopted, foreign_active);
    let _check_zero: u64 = ro_slice[0u64] +% ro_slice[3u64];

    let relocated: |resident|::Relocated<
        ForeignSpace,
        |region|::Access::ReadOnly,
        |region|::ActiveVirtual,
        u64,
        src,
        dst,
        8u64,
        4u64,
        32u64
    > = |resident|::relocate_in::<
        ForeignSpace,
        |region|::Access::ReadOnly,
        |region|::ActiveVirtual,
        |region|::UnknownFill,
        u64,
        src,
        dst,
        8u64,
        4u64,
        32u64
    >(runtime_src, runtime_dst, 32u64, move adopted, move rw_dest, foreign_active, local_active);
    let { destination as local_each, vacated_source as vacated_ro } = relocated;
    let vacated_dst: |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::UnknownFill, dst, 32u64>
        in |region|::Region::Backed & |region|::Region::Vacant =
        |resident|::retire_plain::<
            |region|::ActiveVirtual,
            |region|::Access::ReadWrite,
            |resident|::Movable,
            u64,
            dst,
            8u64,
            4u64,
            32u64
        >(move local_each);
    BothVacated::<src, dst> {
        src_reg: move vacated_ro,
        dst_reg: move vacated_dst
    }
}

// Non-power-of-two stride (24 bytes) on a 4096-byte zero-filled page leaves 16 bytes tail slack.
machine adopt_and_retire_page_with_tail_slack<base: address>(
    runtime_base: address,
    page: |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::ZeroFilled, base, 4096u64>
        in |region|::Region::Backed & |region|::Region::Vacant
) -> |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::UnknownFill, base, 4096u64>
    in |region|::Region::Backed & |region|::Region::Vacant
    requires runtime_base == base, embed(base) % 8 == 0, |region|::no_wrap(base, 4096u64)
    reaches none {
    let tail_addr: address = runtime_base + 4080u64;
    let parts: |region|::VacantRegionParts<
        |region|::ActiveVirtual,
        |region|::Access::ReadWrite,
        |region|::ZeroFilled,
        base,
        4080u64,
        tail_addr,
        16u64
    > = |region|::split_vacant::<
        |region|::ActiveVirtual,
        |region|::Access::ReadWrite,
        |region|::ZeroFilled,
        base,
        4096u64,
        4080u64,
        tail_addr,
        16u64
    >(move page);
    let { left as usable_4080, right as slack_16 } = parts;

    let triples: |each|::EachAt<
        |region|::ActiveVirtual,
        |resident|::Resident<|region|::ActiveVirtual, |region|::Access::ReadWrite, Triple, base>
            in |resident|::Resident::Live<|resident|::Movable>,
        base,
        24u64,
        0u64,
        170u64
    > in |each|::EachAt::Custody = |resident|::adopt_zeroed::<
        |region|::ActiveVirtual,
        |region|::Access::ReadWrite,
        Triple,
        base,
        24u64,
        170u64,
        4080u64
    >(move usable_4080);

    let slice: @[Triple] = |resident|::borrow_slice::<|region|::Access::ReadWrite, |resident|::Movable, Triple, base, 24u64, 170u64>(
        runtime_base,
        170u64,
        @triples
    );
    let _peek: u64 = slice[169u64].third;

    let retired_4080: |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::UnknownFill, base, 4080u64>
        in |region|::Region::Backed & |region|::Region::Vacant =
        |resident|::retire_plain::<
            |region|::ActiveVirtual,
            |region|::Access::ReadWrite,
            |resident|::Movable,
            Triple,
            base,
            24u64,
            170u64,
            4080u64
        >(move triples);

    let slack_unknown: |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::UnknownFill, tail_addr, 16u64>
        in |region|::Region::Backed & |region|::Region::Vacant =
        |region|::forget_zeroed::<|region|::ActiveVirtual, |region|::Access::ReadWrite, tail_addr, 16u64>(
            move slack_16
        );

    |region|::merge_vacant::<
        |region|::ActiveVirtual,
        |region|::Access::ReadWrite,
        |region|::UnknownFill,
        base,
        4080u64,
        tail_addr,
        16u64,
        base,
        4096u64
    >(move retired_4080, move slack_unknown)
}

data MultiSpaceRelocateInput [linear] {
    src: address;
    dst: address;
    ro_zeroed [erased]: |region|::Region<ForeignSpace, |region|::Access::ReadOnly, |region|::ZeroFilled, src, 32u64>
        in |region|::Region::Backed & |region|::Region::Vacant;
    rw_dest [erased]: |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::UnknownFill, dst, 32u64>
        in |region|::Region::Backed & |region|::Region::Vacant;
}

data MultiSpaceRelocateOutput [linear] {
    src: address;
    dst: address;
    vacated [erased]: BothVacated<src, dst>;
}

machine check_read_zeroed_readonly_and_relocate(
    input: MultiSpaceRelocateInput,
    foreign_active: @|region|::ActiveAddressSpace<ForeignSpace> in |region|::ActiveAddressSpace::Active,
    local_active: @|region|::ActiveAddressSpace<|region|::ActiveVirtual> in |region|::ActiveAddressSpace::Active
) -> MultiSpaceRelocateOutput
    requires embed(input.src) % 8 == 0, embed(input.dst) % 8 == 0, |region|::no_wrap(input.src, 32u64)
    reaches none {
    let { src, dst, ro_zeroed, rw_dest } = input;
    let vacated: BothVacated<src, dst> = read_zeroed_readonly_and_relocate::<src, dst>(
        src,
        dst,
        move ro_zeroed,
        move rw_dest,
        foreign_active,
        local_active
    );
    MultiSpaceRelocateOutput {
        src: src,
        dst: dst,
        vacated: move vacated
    }
}

data ZeroPageInput [linear] {
    base: address;
    page [erased]: |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::ZeroFilled, base, 4096u64>
        in |region|::Region::Backed & |region|::Region::Vacant;
}

data UnknownPageOutput [linear] {
    base: address;
    page [erased]: |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::UnknownFill, base, 4096u64>
        in |region|::Region::Backed & |region|::Region::Vacant;
}

machine check_adopt_and_retire_page_with_tail_slack(input: ZeroPageInput) -> UnknownPageOutput
    requires embed(input.base) % 8 == 0, |region|::no_wrap(input.base, 4096u64)
    reaches none {
    let { base, page } = input;
    let out_page: |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::UnknownFill, base, 4096u64>
        in |region|::Region::Backed & |region|::Region::Vacant =
        adopt_and_retire_page_with_tail_slack::<base>(base, move page);
    UnknownPageOutput {
        base: base,
        page: move out_page
    }
}

machine main() reaches none {}
"#;
    assert_accepted_machine(full_source, "check_read_zeroed_readonly_and_relocate");
    assert_accepted_machine(full_source, "check_adopt_and_retire_page_with_tail_slack");
}

#[test]
fn bulk_memory_access_fill_mobility_and_type_laws_fail_closed() {
    // 1. `Unmapped` rejected by `adopt_zeroed`.
    assert_rejected(
        r#"
use {omega}/language/core/memory/each.omg as each;
use {omega}/language/core/memory/region.omg as region;
use {omega}/language/core/memory/resident.omg as resident;

data In [linear] {
    base: address;
    reg [erased]: |region|::Region<|region|::ActiveVirtual, |region|::Access::Unmapped, |region|::ZeroFilled, base, 16u64>
        in |region|::Region::Backed & |region|::Region::Vacant;
}

data Out [linear] {
    base: address;
    res [erased]: |each|::EachAt<
        |region|::ActiveVirtual,
        |resident|::Resident<|region|::ActiveVirtual, |region|::Access::Unmapped, u64, base>
            in |resident|::Resident::Live<|resident|::Movable>,
        base,
        8u64,
        0u64,
        2u64
    > in |each|::EachAt::Custody;
}

machine bad(input: In) -> Out
    requires embed(input.base) % 8 == 0
    reaches none {
    let { base, reg } = input;
    let out: |each|::EachAt<
        |region|::ActiveVirtual,
        |resident|::Resident<|region|::ActiveVirtual, |region|::Access::Unmapped, u64, base>
            in |resident|::Resident::Live<|resident|::Movable>,
        base,
        8u64,
        0u64,
        2u64
    > in |each|::EachAt::Custody =
        |resident|::adopt_zeroed::<|region|::ActiveVirtual, |region|::Access::Unmapped, u64, base, 8u64, 2u64, 16u64>(move reg);
    Out { base: base, res: move out }
}

machine main() reaches none {}
"#,
    );

    // 2. `UnknownFill` rejected by `adopt_zeroed`.
    assert_rejected(
        r#"
use {omega}/language/core/memory/each.omg as each;
use {omega}/language/core/memory/region.omg as region;
use {omega}/language/core/memory/resident.omg as resident;

data In [linear] {
    base: address;
    reg [erased]: |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::UnknownFill, base, 16u64>
        in |region|::Region::Backed & |region|::Region::Vacant;
}

data Out [linear] {
    base: address;
    res [erased]: |each|::EachAt<
        |region|::ActiveVirtual,
        |resident|::Resident<|region|::ActiveVirtual, |region|::Access::ReadWrite, u64, base>
            in |resident|::Resident::Live<|resident|::Movable>,
        base,
        8u64,
        0u64,
        2u64
    > in |each|::EachAt::Custody;
}

machine bad(input: In) -> Out
    requires embed(input.base) % 8 == 0
    reaches none {
    let { base, reg } = input;
    let out: |each|::EachAt<
        |region|::ActiveVirtual,
        |resident|::Resident<|region|::ActiveVirtual, |region|::Access::ReadWrite, u64, base>
            in |resident|::Resident::Live<|resident|::Movable>,
        base,
        8u64,
        0u64,
        2u64
    > in |each|::EachAt::Custody =
        |resident|::adopt_zeroed::<|region|::ActiveVirtual, |region|::Access::ReadWrite, u64, base, 8u64, 2u64, 16u64>(move reg);
    Out { base: base, res: move out }
}

machine main() reaches none {}
"#,
    );

    // 3. `retire_plain` downgrades fill to `UnknownFill`, so re-adopting without re-zeroing rejects.
    assert_rejected(
        r#"
use {omega}/language/core/memory/each.omg as each;
use {omega}/language/core/memory/region.omg as region;
use {omega}/language/core/memory/resident.omg as resident;

data In [linear] {
    base: address;
    reg [erased]: |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::ZeroFilled, base, 16u64>
        in |region|::Region::Backed & |region|::Region::Vacant;
}

data Out [linear] {
    base: address;
    res [erased]: |each|::EachAt<
        |region|::ActiveVirtual,
        |resident|::Resident<|region|::ActiveVirtual, |region|::Access::ReadWrite, u64, base>
            in |resident|::Resident::Live<|resident|::Movable>,
        base,
        8u64,
        0u64,
        2u64
    > in |each|::EachAt::Custody;
}

machine bad(input: In) -> Out
    requires embed(input.base) % 8 == 0, |region|::no_wrap(input.base, 16u64)
    reaches none {
    let { base, reg } = input;
    let first: |each|::EachAt<
        |region|::ActiveVirtual,
        |resident|::Resident<|region|::ActiveVirtual, |region|::Access::ReadWrite, u64, base>
            in |resident|::Resident::Live<|resident|::Movable>,
        base,
        8u64,
        0u64,
        2u64
    > in |each|::EachAt::Custody =
        |resident|::adopt_zeroed::<|region|::ActiveVirtual, |region|::Access::ReadWrite, u64, base, 8u64, 2u64, 16u64>(move reg);
    let retired: |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::UnknownFill, base, 16u64>
        in |region|::Region::Backed & |region|::Region::Vacant =
        |resident|::retire_plain::<|region|::ActiveVirtual, |region|::Access::ReadWrite, |resident|::Movable, u64, base, 8u64, 2u64, 16u64>(move first);
    let second: |each|::EachAt<
        |region|::ActiveVirtual,
        |resident|::Resident<|region|::ActiveVirtual, |region|::Access::ReadWrite, u64, base>
            in |resident|::Resident::Live<|resident|::Movable>,
        base,
        8u64,
        0u64,
        2u64
    > in |each|::EachAt::Custody =
        |resident|::adopt_zeroed::<|region|::ActiveVirtual, |region|::Access::ReadWrite, u64, base, 8u64, 2u64, 16u64>(move retired);
    Out { base: base, res: move second }
}

machine main() reaches none {}
"#,
    );

    // 4. `Pinned` residents rejected by `borrow_slice_mut`.
    assert_rejected(
        r#"
use {omega}/language/core/memory/each.omg as each;
use {omega}/language/core/memory/region.omg as region;
use {omega}/language/core/memory/resident.omg as resident;

data PinnedRun [linear] {
    base: address;
    residents [erased]: |each|::EachAt<
        |region|::ActiveVirtual,
        |resident|::Resident<|region|::ActiveVirtual, |region|::Access::ReadWrite, u64, base>
            in |resident|::Resident::Live<|resident|::Pinned>,
        base,
        8u64,
        0u64,
        2u64
    > in |each|::EachAt::Custody;
}

machine bad(run: @mutable PinnedRun)
    requires embed(run.base) % 8 == 0
    reaches none {
    let _bad: @mutable [u64] = |resident|::borrow_slice_mut::<u64, run.base, 8u64, 2u64>(run.base, 2u64, @mutable run.residents);
}

machine main() reaches none {}
"#,
    );

    // 5. `Pinned` residents rejected by `relocate`.
    assert_rejected(
        r#"
use {omega}/language/core/memory/each.omg as each;
use {omega}/language/core/memory/region.omg as region;
use {omega}/language/core/memory/resident.omg as resident;

data In [linear] {
    src: address;
    dst: address;
    residents [erased]: |each|::EachAt<
        |region|::ActiveVirtual,
        |resident|::Resident<|region|::ActiveVirtual, |region|::Access::ReadWrite, u64, src>
            in |resident|::Resident::Live<|resident|::Pinned>,
        src,
        8u64,
        0u64,
        2u64
    > in |each|::EachAt::Custody;
    dest [erased]: |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::UnknownFill, dst, 16u64>
        in |region|::Region::Backed & |region|::Region::Vacant;
}

data Out [linear] {
    src: address;
    dst: address;
    moved [erased]: |resident|::Relocated<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::ActiveVirtual, u64, src, dst, 8u64, 2u64, 16u64>;
}

machine bad(input: In) -> Out
    requires embed(input.src) % 8 == 0, embed(input.dst) % 8 == 0, |region|::no_wrap(input.src, 16u64)
    reaches none {
    let { src, dst, residents, dest } = input;
    let moved: |resident|::Relocated<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::ActiveVirtual, u64, src, dst, 8u64, 2u64, 16u64> =
        |resident|::relocate::<|region|::Access::ReadWrite, |region|::UnknownFill, u64, src, dst, 8u64, 2u64, 16u64>(
            src,
            dst,
            16u64,
            move residents,
            move dest
        );
    Out { src: src, dst: dst, moved: move moved }
}

machine main() reaches none {}
"#,
    );

    // 6. Linear `Value` rejected by `retire_plain`.
    assert_rejected(
        r#"
use {omega}/language/core/memory/each.omg as each;
use {omega}/language/core/memory/region.omg as region;
use {omega}/language/core/memory/resident.omg as resident;

data LinearHandle [linear] {
    id: u64;
}

data In [linear] {
    base: address;
    residents [erased]: |each|::EachAt<
        |region|::ActiveVirtual,
        |resident|::Resident<|region|::ActiveVirtual, |region|::Access::ReadWrite, LinearHandle, base>
            in |resident|::Resident::Live<|resident|::Movable>,
        base,
        8u64,
        0u64,
        2u64
    > in |each|::EachAt::Custody;
}

data Out [linear] {
    base: address;
    reg [erased]: |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::UnknownFill, base, 16u64>
        in |region|::Region::Backed & |region|::Region::Vacant;
}

machine bad(input: In) -> Out
    requires |region|::no_wrap(input.base, 16u64)
    reaches none {
    let { base, residents } = input;
    let reg: |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::UnknownFill, base, 16u64>
        in |region|::Region::Backed & |region|::Region::Vacant =
        |resident|::retire_plain::<|region|::ActiveVirtual, |region|::Access::ReadWrite, |resident|::Movable, LinearHandle, base, 8u64, 2u64, 16u64>(
            move residents
        );
    Out { base: base, reg: move reg }
}

machine main() reaches none {}
"#,
    );

    // 7. `address` rejected by `zero_initialize` (not zero-valid plain data).
    assert_rejected(
        r#"
use {omega}/language/core/memory/each.omg as each;
use {omega}/language/core/memory/region.omg as region;
use {omega}/language/core/memory/resident.omg as resident;

data In [linear] {
    base: address;
    reg [erased]: |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::UnknownFill, base, 16u64>
        in |region|::Region::Backed & |region|::Region::Vacant;
}

data Out [linear] {
    base: address;
    res [erased]: |each|::EachAt<
        |region|::ActiveVirtual,
        |resident|::Resident<|region|::ActiveVirtual, |region|::Access::ReadWrite, address, base>
            in |resident|::Resident::Live<|resident|::Movable>,
        base,
        8u64,
        0u64,
        2u64
    > in |each|::EachAt::Custody;
}

machine bad(input: In) -> Out
    requires embed(input.base) % 8 == 0
    reaches none {
    let { base, reg } = input;
    let res: |each|::EachAt<
        |region|::ActiveVirtual,
        |resident|::Resident<|region|::ActiveVirtual, |region|::Access::ReadWrite, address, base>
            in |resident|::Resident::Live<|resident|::Movable>,
        base,
        8u64,
        0u64,
        2u64
    > in |each|::EachAt::Custody =
        |resident|::zero_initialize::<|region|::UnknownFill, address, base, 8u64, 2u64, 16u64>(
            base,
            16u64,
            move reg
        );
    Out { base: base, res: move res }
}

machine main() reaches none {}
"#,
    );

    // 8. Unaligned `base + 1` rejected by `zero_initialize` for `u64` (align 8).
    assert_rejected(
        r#"
use {omega}/language/core/memory/each.omg as each;
use {omega}/language/core/memory/region.omg as region;
use {omega}/language/core/memory/resident.omg as resident;

data In [linear] {
    base: address;
    reg [erased]: |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::UnknownFill, base, 32u64>
        in |region|::Region::Backed & |region|::Region::Vacant;
}

data Out [linear] {
    base: address;
    reg [erased]: |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::UnknownFill, base, 32u64>
        in |region|::Region::Backed & |region|::Region::Vacant;
}

machine bad(input: In) -> Out
    requires embed(input.base) % 8 == 0, |region|::no_wrap(input.base, 32u64)
    reaches none {
    let { base, reg } = input;
    let bad_addr: address = base + 1u64;
    let parts: |region|::VacantRegionParts<
        |region|::ActiveVirtual,
        |region|::Access::ReadWrite,
        |region|::UnknownFill,
        base,
        1u64,
        bad_addr,
        31u64
    > = |region|::split_vacant::<
        |region|::ActiveVirtual,
        |region|::Access::ReadWrite,
        |region|::UnknownFill,
        base,
        32u64,
        1u64,
        bad_addr,
        31u64
    >(move reg);
    let { left as prefix_1, right as unaligned_31 } = parts;
    let tail_addr: address = bad_addr + 16u64;
    let parts2: |region|::VacantRegionParts<
        |region|::ActiveVirtual,
        |region|::Access::ReadWrite,
        |region|::UnknownFill,
        bad_addr,
        16u64,
        tail_addr,
        15u64
    > = |region|::split_vacant::<
        |region|::ActiveVirtual,
        |region|::Access::ReadWrite,
        |region|::UnknownFill,
        bad_addr,
        31u64,
        16u64,
        tail_addr,
        15u64
    >(move unaligned_31);
    let { left as unaligned_16, right as tail_15 } = parts2;
    let init: |each|::EachAt<
        |region|::ActiveVirtual,
        |resident|::Resident<|region|::ActiveVirtual, |region|::Access::ReadWrite, u64, bad_addr>
            in |resident|::Resident::Live<|resident|::Movable>,
        bad_addr,
        8u64,
        0u64,
        2u64
    > in |each|::EachAt::Custody = |resident|::zero_initialize::<|region|::UnknownFill, u64, bad_addr, 8u64, 2u64, 16u64>(
        bad_addr,
        16u64,
        move unaligned_16
    );
    let retired: |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::UnknownFill, bad_addr, 16u64>
        in |region|::Region::Backed & |region|::Region::Vacant =
        |resident|::retire_plain::<|region|::ActiveVirtual, |region|::Access::ReadWrite, |resident|::Movable, u64, bad_addr, 8u64, 2u64, 16u64>(
            move init
        );
    let m1: |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::UnknownFill, bad_addr, 31u64>
        in |region|::Region::Backed & |region|::Region::Vacant =
        |region|::merge_vacant::<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::UnknownFill, bad_addr, 16u64, tail_addr, 15u64, bad_addr, 31u64>(
            move retired,
            move tail_15
        );
    let merged: |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::UnknownFill, base, 32u64>
        in |region|::Region::Backed & |region|::Region::Vacant =
        |region|::merge_vacant::<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::UnknownFill, base, 1u64, bad_addr, 31u64, base, 32u64>(
            move prefix_1,
            move m1
        );
    Out { base: base, reg: move merged }
}

machine main() reaches none {}
"#,
    );
}
