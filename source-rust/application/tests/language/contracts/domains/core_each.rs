// End-to-end integration tests (Psi + native execution and compile-time
// negative twins) for bundled `core/memory/each.omg`:
// - Unpositioned `EachQuantity` (commutative merge, split, loan conservative
//   union over heterogeneous lenders, linear/erased enforcement).
// - Positioned contiguous `Each` (`u64` base) for 100% memory-agnostic linear
//   erased obligations (`InstalledHandler<index>`, `ZeroToken`, `shift_left`,
//   `shift_right`, `borrow_one`, `borrow_one_mut`).
// - Positioned contiguous `EachAt` (`address` base) holding `Resident` cells
//   in both Psi and native execution.
// - Positioned sparse `SparseEach` & `SparseEachAt` (holes `{0} U {5}`,
//   punch-out + borrow + reinsert + coalesce via `sparse_into_range`, and
//   negative twins for duplicates, holes, non-empty retire, and incomplete
//   range reassembly).

use crate::program;

#[test]
fn each_quantity_memory_agnostic_and_heterogeneous_loans_run_natively_and_in_psi() {
    let source = r#"
use {omega}/language/core/memory/each.omg as each;

data PermitUnit {}

data ZeroToken [linear, erased] {}

machine mint_token() -> ZeroToken
    reaches none {
    ZeroToken {}
}

machine retire_token(token: ZeroToken)
    reaches none {
    let {} = token;
}

data Driver {
    state: u64;
}

data BorrowedRegistration<'driver> [linear, erased] {}

machine register_driver<'driver>(driver: @'driver Driver) -> BorrowedRegistration<'driver>
    reaches none {
    let _peek: u64 = driver.state;
    BorrowedRegistration {}
}

machine unregister_driver<'driver>(reg: BorrowedRegistration<'driver>)
    reaches none {
    let {} = reg;
}

machine main() crashes? Trap {
    // 1. Memory-agnostic unpositioned quantity bag with commutative merge.
    let e0: |each|::EachQuantity<PermitUnit, ZeroToken, 0u64> in |each|::EachQuantity::Custody =
        |each|::empty_quantity::<PermitUnit, ZeroToken>();
    let t1: ZeroToken = mint_token();
    let t2: ZeroToken = mint_token();
    let q1: |each|::EachQuantity<PermitUnit, ZeroToken, 1u64> in |each|::EachQuantity::Custody =
        |each|::from_one_quantity::<PermitUnit, ZeroToken>(move t1);
    let q2: |each|::EachQuantity<PermitUnit, ZeroToken, 1u64> in |each|::EachQuantity::Custody =
        |each|::from_one_quantity::<PermitUnit, ZeroToken>(move t2);
    // Commutative merge: q2 + q1 and merging with empty.
    let q1_with_empty: |each|::EachQuantity<PermitUnit, ZeroToken, 1u64> in |each|::EachQuantity::Custody =
        |each|::merge_quantity::<PermitUnit, ZeroToken, 0u64, 1u64, 1u64>(move e0, move q1);
    let q_both: |each|::EachQuantity<PermitUnit, ZeroToken, 2u64> in |each|::EachQuantity::Custody =
        |each|::merge_quantity::<PermitUnit, ZeroToken, 1u64, 1u64, 2u64>(move q2, move q1_with_empty);
    let parts: |each|::EachQuantityParts<PermitUnit, ZeroToken, 1u64, 1u64> =
        |each|::split_quantity::<PermitUnit, ZeroToken, 2u64, 1u64, 1u64>(move q_both);
    let { left as p1, right as p2 } = parts;
    let out1: ZeroToken = |each|::into_one_quantity::<PermitUnit, ZeroToken, 1u64>(move p1);
    let out2: ZeroToken = |each|::into_one_quantity::<PermitUnit, ZeroToken, 1u64>(move p2);
    retire_token(move out1);
    retire_token(move out2);

    let e_final: |each|::EachQuantity<PermitUnit, ZeroToken, 0u64> in |each|::EachQuantity::Custody =
        |each|::empty_quantity::<PermitUnit, ZeroToken>();
    |each|::retire_empty_quantity::<PermitUnit, ZeroToken, 0u64>(move e_final);

    // 2. Heterogeneous lenders merged into one EachQuantity: both lenders stay
    // borrowed until all extracted obligations are discharged and retired.
    mutable driver_a: Driver = Driver { state: 10u64 };
    mutable driver_b: Driver = Driver { state: 20u64 };
    let reg_a: BorrowedRegistration<'_> = register_driver(@driver_a);
    let reg_b: BorrowedRegistration<'_> = register_driver(@driver_b);
    let qa: |each|::EachQuantity<PermitUnit, BorrowedRegistration<'_>, 1u64> in |each|::EachQuantity::Custody =
        |each|::from_one_quantity::<PermitUnit, BorrowedRegistration<'_>>(move reg_a);
    let qb: |each|::EachQuantity<PermitUnit, BorrowedRegistration<'_>, 1u64> in |each|::EachQuantity::Custody =
        |each|::from_one_quantity::<PermitUnit, BorrowedRegistration<'_>>(move reg_b);
    let q_merged: |each|::EachQuantity<PermitUnit, BorrowedRegistration<'_>, 2u64> in |each|::EachQuantity::Custody =
        |each|::merge_quantity::<PermitUnit, BorrowedRegistration<'_>, 1u64, 1u64, 2u64>(move qa, move qb);
    let q_split: |each|::EachQuantityParts<PermitUnit, BorrowedRegistration<'_>, 1u64, 1u64> =
        |each|::split_quantity::<PermitUnit, BorrowedRegistration<'_>, 2u64, 1u64, 1u64>(move q_merged);
    let { left as r_left, right as r_right } = q_split;
    let ex_a: BorrowedRegistration<'_> =
        |each|::into_one_quantity::<PermitUnit, BorrowedRegistration<'_>, 1u64>(move r_left);
    let ex_b: BorrowedRegistration<'_> =
        |each|::into_one_quantity::<PermitUnit, BorrowedRegistration<'_>, 1u64>(move r_right);
    unregister_driver(move ex_a);
    unregister_driver(move ex_b);
    // Both lenders are mutable again now that the custody chain is fully discharged.
    driver_a.state = 30u64;
    driver_b.state = 40u64;
    transition (driver_a.state +% driver_b.state) == 70u64 {
        true -> {},
        false -> { crash Trap; },
    }
}
"#;
    program::assert_silent_return(source);
}

#[test]
fn each_contiguous_u64_handlers_shift_and_borrow_run_natively_and_in_psi() {
    let source = r#"
use {omega}/language/core/memory/each.omg as each;

data IrqSpace {}

data InstalledHandler<index: u64> [linear, erased] {}

machine install_handler<index: u64>() -> InstalledHandler<index>
    reaches none {
    InstalledHandler::<index> {}
}

machine verify_handler<index: u64>(
    handler: @InstalledHandler<index>,
    expected: u64
) -> u64
    requires expected == index
    reaches none {
    let _h: @InstalledHandler<index> = handler;
    expected
}

machine remove_handler<index: u64>(handler: InstalledHandler<index>) -> u64
    reaches none {
    let {} = handler;
    index
}

machine main() crashes? Trap {
    // Base = 100, stride = 4: index 0 -> 100, index 1 -> 104.
    let h0: InstalledHandler<100u64> = install_handler::<100u64>();
    let h1: InstalledHandler<104u64> = install_handler::<104u64>();
    let e0: |each|::Each<IrqSpace, InstalledHandler<100u64>, 100u64, 4u64, 0u64, 1u64>
        in |each|::Each::Custody =
        |each|::from_one::<IrqSpace, InstalledHandler<100u64>, InstalledHandler<100u64>, 100u64, 4u64, 0u64, 1u64>(
            move h0
        );
    let e1: |each|::Each<IrqSpace, InstalledHandler<100u64>, 100u64, 4u64, 1u64, 2u64>
        in |each|::Each::Custody =
        |each|::from_one::<IrqSpace, InstalledHandler<100u64>, InstalledHandler<104u64>, 100u64, 4u64, 1u64, 2u64>(
            move h1
        );
    let both: |each|::Each<IrqSpace, InstalledHandler<100u64>, 100u64, 4u64, 0u64, 2u64>
        in |each|::Each::Custody =
        |each|::merge::<IrqSpace, InstalledHandler<100u64>, 100u64, 4u64, 0u64, 1u64, 1u64, 2u64, 0u64, 2u64>(
            move e0,
            move e1
        );

    // Borrow slot 1 without splitting: index 1 => 100 + 1 * 4 == 104.
    let b1: @InstalledHandler<104u64> =
        |each|::borrow_one::<IrqSpace, InstalledHandler<100u64>, InstalledHandler<104u64>, 100u64, 4u64, 0u64, 2u64, 1u64>(
            @both
        );
    let observed_104: u64 = verify_handler::<104u64>(b1, 104u64);

    // Split into [0, 1) and [1, 2), re-anchor [1, 2) via shift_left (new_base=104, [0, 1)),
    // then shift_right back to (base=100, [1, 2)).
    let parts: |each|::EachParts<IrqSpace, InstalledHandler<100u64>, 100u64, 4u64, 0u64, 1u64, 2u64> =
        |each|::split::<IrqSpace, InstalledHandler<100u64>, 100u64, 4u64, 0u64, 2u64, 1u64>(move both);
    let { left as left_one, right as right_one } = parts;

    let shifted: |each|::Each<IrqSpace, InstalledHandler<104u64>, 104u64, 4u64, 0u64, 1u64>
        in |each|::Each::Custody =
        |each|::shift_left::<IrqSpace, InstalledHandler<100u64>, InstalledHandler<104u64>, 100u64, 104u64, 4u64, 1u64, 2u64, 1u64, 0u64, 1u64>(
            move right_one
        );
    let restored: |each|::Each<IrqSpace, InstalledHandler<100u64>, 100u64, 4u64, 1u64, 2u64>
        in |each|::Each::Custody =
        |each|::shift_right::<IrqSpace, InstalledHandler<104u64>, InstalledHandler<100u64>, 104u64, 100u64, 4u64, 0u64, 1u64, 1u64, 1u64, 2u64>(
            move shifted
        );

    let out0: InstalledHandler<100u64> =
        |each|::into_one::<IrqSpace, InstalledHandler<100u64>, InstalledHandler<100u64>, 100u64, 4u64, 0u64, 1u64, 0u64>(
            move left_one
        );
    let out1: InstalledHandler<104u64> =
        |each|::into_one::<IrqSpace, InstalledHandler<100u64>, InstalledHandler<104u64>, 100u64, 4u64, 1u64, 2u64, 1u64>(
            move restored
        );
    let sum: u64 = observed_104 +% remove_handler::<100u64>(move out0) +% remove_handler::<104u64>(move out1);
    transition sum == 308u64 {
        true -> {},
        false -> { crash Trap; },
    }
}
"#;
    program::assert_silent_return(source);
}

#[test]
fn each_at_resident_collection_roundtrip_runs_natively_and_in_psi() {
    let source = r#"
use {omega}/language/core/memory/each.omg as each;
use {omega}/language/core/memory/region.omg as region;
use {omega}/language/core/memory/resident.omg as resident;

data SlotSpace {}

data Pair {
    left: u8;
    right: u8;
}

data Empty {}

machine read_slot_pair<slot_addr: address>(
    runtime_addr: address,
    res: @|resident|::Resident<|region|::ActiveVirtual, |region|::Access::ReadWrite, Pair, slot_addr>
        in |resident|::Resident::Live<|resident|::Movable>
) -> u64
    requires runtime_addr == slot_addr
    reaches none {
    let view: @Pair =
        |resident|::borrow_resident::<|region|::Access::ReadWrite, |resident|::Movable, Pair, slot_addr>(
            runtime_addr,
            res
        );
    (view.left as u64) +% (view.right as u64)
}

machine bump_slot_pair<slot_addr: address>(
    runtime_addr: address,
    res: @mutable |resident|::Resident<|region|::ActiveVirtual, |region|::Access::ReadWrite, Pair, slot_addr>
        in |resident|::Resident::Live<|resident|::Movable>,
    delta: u8
)
    requires runtime_addr == slot_addr
    reaches none {
    let view: @mutable Pair =
        |resident|::borrow_resident_mut::<Pair, slot_addr>(runtime_addr, res);
    view.left = view.left +% delta;
    view.right = view.right +% delta;
}

EachAtScope satisfies |resident|::StackRegionScope<8, Empty, u64> {
    machine run<base: address>(
        runtime_base: address,
        reg: |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::UnknownFill, base, 8u64>
            in |region|::Region::Backed & |region|::Region::Vacant,
        context: Empty
    ) -> |resident|::StackRegionReturn<base, 8u64, u64>
        requires runtime_base == base, embed(base) % 8 == 0
        reaches none {
        let slot1_addr: address = runtime_base + 2u64;
        let split_a: |region|::VacantRegionParts<
            |region|::ActiveVirtual,
            |region|::Access::ReadWrite,
            |region|::UnknownFill,
            base,
            2u64,
            slot1_addr,
            6u64
        > = |region|::split_vacant::<
            |region|::ActiveVirtual,
            |region|::Access::ReadWrite,
            |region|::UnknownFill,
            base,
            8u64,
            2u64,
            slot1_addr,
            6u64
        >(move reg);
        let { left as reg0, right as rest_reg } = split_a;
        let tail_addr: address = slot1_addr + 2u64;

        let split_b: |region|::VacantRegionParts<
            |region|::ActiveVirtual,
            |region|::Access::ReadWrite,
            |region|::UnknownFill,
            slot1_addr,
            2u64,
            tail_addr,
            4u64
        > = |region|::split_vacant::<
            |region|::ActiveVirtual,
            |region|::Access::ReadWrite,
            |region|::UnknownFill,
            slot1_addr,
            6u64,
            2u64,
            tail_addr,
            4u64
        >(move rest_reg);
        let { left as reg1, right as tail_reg } = split_b;

        let res0: |resident|::Resident<|region|::ActiveVirtual, |region|::Access::ReadWrite, Pair, base>
            in |resident|::Resident::Live<|resident|::Movable> =
            |resident|::initialize::<|region|::UnknownFill, Pair, base, 2u64>(
                runtime_base,
                move reg0,
                Pair { left: 10u8, right: 20u8 }
            );
        let res1: |resident|::Resident<|region|::ActiveVirtual, |region|::Access::ReadWrite, Pair, slot1_addr>
            in |resident|::Resident::Live<|resident|::Movable> =
            |resident|::initialize::<|region|::UnknownFill, Pair, slot1_addr, 2u64>(
                slot1_addr,
                move reg1,
                Pair { left: 30u8, right: 40u8 }
            );

        // Insert both Residents into one contiguous EachAt<[0, 2)>.
        let e0: |each|::EachAt<
            SlotSpace,
            |resident|::Resident<|region|::ActiveVirtual, |region|::Access::ReadWrite, Pair, base>
                in |resident|::Resident::Live<|resident|::Movable>,
            base,
            2u64,
            0u64,
            1u64
        > in |each|::EachAt::Custody = |each|::from_one_at::<
            SlotSpace,
            |resident|::Resident<|region|::ActiveVirtual, |region|::Access::ReadWrite, Pair, base>
                in |resident|::Resident::Live<|resident|::Movable>,
            |resident|::Resident<|region|::ActiveVirtual, |region|::Access::ReadWrite, Pair, base>
                in |resident|::Resident::Live<|resident|::Movable>,
            base,
            2u64,
            0u64,
            1u64
        >(move res0);

        let e1: |each|::EachAt<
            SlotSpace,
            |resident|::Resident<|region|::ActiveVirtual, |region|::Access::ReadWrite, Pair, base>
                in |resident|::Resident::Live<|resident|::Movable>,
            base,
            2u64,
            1u64,
            2u64
        > in |each|::EachAt::Custody = |each|::from_one_at::<
            SlotSpace,
            |resident|::Resident<|region|::ActiveVirtual, |region|::Access::ReadWrite, Pair, base>
                in |resident|::Resident::Live<|resident|::Movable>,
            |resident|::Resident<|region|::ActiveVirtual, |region|::Access::ReadWrite, Pair, slot1_addr>
                in |resident|::Resident::Live<|resident|::Movable>,
            base,
            2u64,
            1u64,
            2u64
        >(move res1);

        mutable all: |each|::EachAt<
            SlotSpace,
            |resident|::Resident<|region|::ActiveVirtual, |region|::Access::ReadWrite, Pair, base>
                in |resident|::Resident::Live<|resident|::Movable>,
            base,
            2u64,
            0u64,
            2u64
        > in |each|::EachAt::Custody = |each|::merge_at::<
            SlotSpace,
            |resident|::Resident<|region|::ActiveVirtual, |region|::Access::ReadWrite, Pair, base>
                in |resident|::Resident::Live<|resident|::Movable>,
            base,
            2u64,
            0u64,
            1u64,
            1u64,
            2u64,
            0u64,
            2u64
        >(move e0, move e1);

        // Shared borrow of slot 0 and mutable borrow of slot 1 directly through EachAt.
        let ref0: @|resident|::Resident<|region|::ActiveVirtual, |region|::Access::ReadWrite, Pair, base>
            in |resident|::Resident::Live<|resident|::Movable> =
            |each|::borrow_one_at::<
                SlotSpace,
                |resident|::Resident<|region|::ActiveVirtual, |region|::Access::ReadWrite, Pair, base>
                    in |resident|::Resident::Live<|resident|::Movable>,
                |resident|::Resident<|region|::ActiveVirtual, |region|::Access::ReadWrite, Pair, base>
                    in |resident|::Resident::Live<|resident|::Movable>,
                base,
                2u64,
                0u64,
                2u64,
                0u64,
                base
            >(@all);
        let sum0: u64 = read_slot_pair::<base>(runtime_base, ref0);
        let mut1: @mutable |resident|::Resident<|region|::ActiveVirtual, |region|::Access::ReadWrite, Pair, slot1_addr>
            in |resident|::Resident::Live<|resident|::Movable> =
            |each|::borrow_one_mut_at::<
                SlotSpace,
                |resident|::Resident<|region|::ActiveVirtual, |region|::Access::ReadWrite, Pair, base>
                    in |resident|::Resident::Live<|resident|::Movable>,
                |resident|::Resident<|region|::ActiveVirtual, |region|::Access::ReadWrite, Pair, slot1_addr>
                    in |resident|::Resident::Live<|resident|::Movable>,
                base,
                2u64,
                0u64,
                2u64,
                1u64,
                slot1_addr
            >(@mutable all);
        bump_slot_pair::<slot1_addr>(slot1_addr, mut1, 5u8);

        // Split EachAt, extract both Residents, move_out both values, merge back to Region.
        let parts: |each|::EachAtParts<
            SlotSpace,
            |resident|::Resident<|region|::ActiveVirtual, |region|::Access::ReadWrite, Pair, base>
                in |resident|::Resident::Live<|resident|::Movable>,
            base,
            2u64,
            0u64,
            1u64,
            2u64
        > = |each|::split_at::<
            SlotSpace,
            |resident|::Resident<|region|::ActiveVirtual, |region|::Access::ReadWrite, Pair, base>
                in |resident|::Resident::Live<|resident|::Movable>,
            base,
            2u64,
            0u64,
            2u64,
            1u64
        >(move all);
        let { left as part0, right as part1 } = parts;

        let out_res0: |resident|::Resident<|region|::ActiveVirtual, |region|::Access::ReadWrite, Pair, base>
            in |resident|::Resident::Live<|resident|::Movable> =
            |each|::into_one_at::<
                SlotSpace,
                |resident|::Resident<|region|::ActiveVirtual, |region|::Access::ReadWrite, Pair, base>
                    in |resident|::Resident::Live<|resident|::Movable>,
                |resident|::Resident<|region|::ActiveVirtual, |region|::Access::ReadWrite, Pair, base>
                    in |resident|::Resident::Live<|resident|::Movable>,
                base,
                2u64,
                0u64,
                1u64,
                0u64,
                base
            >(move part0);
        let out_res1: |resident|::Resident<|region|::ActiveVirtual, |region|::Access::ReadWrite, Pair, slot1_addr>
            in |resident|::Resident::Live<|resident|::Movable> =
            |each|::into_one_at::<
                SlotSpace,
                |resident|::Resident<|region|::ActiveVirtual, |region|::Access::ReadWrite, Pair, base>
                    in |resident|::Resident::Live<|resident|::Movable>,
                |resident|::Resident<|region|::ActiveVirtual, |region|::Access::ReadWrite, Pair, slot1_addr>
                    in |resident|::Resident::Live<|resident|::Movable>,
                base,
                2u64,
                1u64,
                2u64,
                1u64,
                slot1_addr
            >(move part1);

        let moved0: |resident|::MovedOut<|region|::ActiveVirtual, Pair, base, 2u64> =
            |resident|::move_out::<Pair, base, 2u64>(runtime_base, move out_res0);
        let { value as v0, vacated as vac0 } = moved0;

        let moved1: |resident|::MovedOut<|region|::ActiveVirtual, Pair, slot1_addr, 2u64> =
            |resident|::move_out::<Pair, slot1_addr, 2u64>(slot1_addr, move out_res1);
        let { value as v1, vacated as vac1 } = moved1;

        let merged_rest: |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::UnknownFill, slot1_addr, 6u64>
            in |region|::Region::Backed & |region|::Region::Vacant =
            |region|::merge_vacant::<
                |region|::ActiveVirtual,
                |region|::Access::ReadWrite,
                |region|::UnknownFill,
                slot1_addr,
                2u64,
                tail_addr,
                4u64,
                slot1_addr,
                6u64
            >(move vac1, move tail_reg);

        let merged: |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::UnknownFill, base, 8u64>
            in |region|::Region::Backed & |region|::Region::Vacant =
            |region|::merge_vacant::<
                |region|::ActiveVirtual,
                |region|::Access::ReadWrite,
                |region|::UnknownFill,
                base,
                2u64,
                slot1_addr,
                6u64,
                base,
                8u64
            >(move vac0, move merged_rest);

        let {} = context;
        |resident|::StackRegionReturn {
            region: move merged,
            output: sum0 +% (v0.left as u64) +% (v0.right as u64) +% (v1.left as u64) +% (v1.right as u64),
        }
    }
}

machine main() crashes? Trap {
    mutable storage: [u64; 1] = [0u64];
    let total: u64 = |resident|::with_stack_region::<1, 8, Empty, u64, EachAtScope>(
        @mutable storage,
        Empty {}
    );
    // sum0 (30) + v0 (30) + v1 (35 + 45 = 80) = 140.
    transition total == 140u64 {
        true -> {},
        false -> { crash Trap; },
    }
}
"#;
    program::assert_silent_return(source);
}

#[test]
fn sparse_each_holes_punch_out_and_coalesce_run_natively_and_in_psi() {
    let source = r#"
use {omega}/language/core/memory/each.omg as each;

data SlotSpace {}

data SlotToken<index: u64> [linear, erased] {}

machine mint_slot<index: u64>() -> SlotToken<index>
    reaches none {
    SlotToken::<index> {}
}

machine verify_slot<index: u64>(slot: @SlotToken<index>, expected: u64) -> u64
    requires expected == index
    reaches none {
    let _s: @SlotToken<index> = slot;
    expected
}

machine retire_slot<index: u64>(slot: SlotToken<index>) -> u64
    reaches none {
    let {} = slot;
    index
}

machine main() crashes? Trap {
    // 1. Disjoint holes {0} U {5}, borrow both, split both, retire empty.
    let s0: |each|::SparseEach<SlotSpace, SlotToken<0u64>, 0u64, 1u64> in |each|::SparseEach::Custody =
        |each|::sparse_from_one::<SlotSpace, SlotToken<0u64>, SlotToken<0u64>, 0u64, 1u64, 0u64>(
            mint_slot::<0u64>()
        );
    let s5: |each|::SparseEach<SlotSpace, SlotToken<0u64>, 0u64, 1u64> in |each|::SparseEach::Custody =
        |each|::sparse_from_one::<SlotSpace, SlotToken<0u64>, SlotToken<5u64>, 0u64, 1u64, 5u64>(
            mint_slot::<5u64>()
        );
    let s05: |each|::SparseEach<SlotSpace, SlotToken<0u64>, 0u64, 1u64> in |each|::SparseEach::Custody =
        |each|::sparse_merge::<SlotSpace, SlotToken<0u64>, 0u64, 1u64>(move s0, move s5);
    let b5: @SlotToken<5u64> =
        |each|::sparse_borrow_one::<SlotSpace, SlotToken<0u64>, SlotToken<5u64>, 0u64, 1u64, 5u64>(@s05);
    let v5: u64 = verify_slot::<5u64>(b5, 5u64);
    let split5: |each|::SparseEachSplit<SlotSpace, SlotToken<0u64>, SlotToken<5u64>, 0u64, 1u64> =
        |each|::sparse_split_one::<SlotSpace, SlotToken<0u64>, SlotToken<5u64>, 0u64, 1u64, 5u64>(move s05);
    let { element as out5, rest as only0 } = split5;
    let split0: |each|::SparseEachSplit<SlotSpace, SlotToken<0u64>, SlotToken<0u64>, 0u64, 1u64> =
        |each|::sparse_split_one::<SlotSpace, SlotToken<0u64>, SlotToken<0u64>, 0u64, 1u64, 0u64>(move only0);
    let { element as out0, rest as empty_sparse } = split0;
    |each|::sparse_retire_empty::<SlotSpace, SlotToken<0u64>, 0u64, 1u64>(move empty_sparse);

    // 2. Contiguous [0, 4) -> sparse -> punch out 2 -> borrow 0, 1, 3 -> reinsert 2 -> coalesce to [0, 4).
    let r0: |each|::Each<SlotSpace, SlotToken<0u64>, 0u64, 1u64, 0u64, 1u64> in |each|::Each::Custody =
        |each|::from_one::<SlotSpace, SlotToken<0u64>, SlotToken<0u64>, 0u64, 1u64, 0u64, 1u64>(mint_slot::<0u64>());
    let r1: |each|::Each<SlotSpace, SlotToken<0u64>, 0u64, 1u64, 1u64, 2u64> in |each|::Each::Custody =
        |each|::from_one::<SlotSpace, SlotToken<0u64>, SlotToken<1u64>, 0u64, 1u64, 1u64, 2u64>(mint_slot::<1u64>());
    let r2: |each|::Each<SlotSpace, SlotToken<0u64>, 0u64, 1u64, 2u64, 3u64> in |each|::Each::Custody =
        |each|::from_one::<SlotSpace, SlotToken<0u64>, SlotToken<2u64>, 0u64, 1u64, 2u64, 3u64>(mint_slot::<2u64>());
    let r3: |each|::Each<SlotSpace, SlotToken<0u64>, 0u64, 1u64, 3u64, 4u64> in |each|::Each::Custody =
        |each|::from_one::<SlotSpace, SlotToken<0u64>, SlotToken<3u64>, 0u64, 1u64, 3u64, 4u64>(mint_slot::<3u64>());
    let r02: |each|::Each<SlotSpace, SlotToken<0u64>, 0u64, 1u64, 0u64, 2u64> in |each|::Each::Custody =
        |each|::merge::<SlotSpace, SlotToken<0u64>, 0u64, 1u64, 0u64, 1u64, 1u64, 2u64, 0u64, 2u64>(move r0, move r1);
    let r24: |each|::Each<SlotSpace, SlotToken<0u64>, 0u64, 1u64, 2u64, 4u64> in |each|::Each::Custody =
        |each|::merge::<SlotSpace, SlotToken<0u64>, 0u64, 1u64, 2u64, 3u64, 3u64, 4u64, 2u64, 4u64>(move r2, move r3);
    let r04: |each|::Each<SlotSpace, SlotToken<0u64>, 0u64, 1u64, 0u64, 4u64> in |each|::Each::Custody =
        |each|::merge::<SlotSpace, SlotToken<0u64>, 0u64, 1u64, 0u64, 2u64, 2u64, 4u64, 0u64, 4u64>(move r02, move r24);

    let sp04: |each|::SparseEach<SlotSpace, SlotToken<0u64>, 0u64, 1u64> in |each|::SparseEach::Custody =
        |each|::sparse_from_range::<SlotSpace, SlotToken<0u64>, 0u64, 1u64, 0u64, 4u64>(move r04);
    let punched: |each|::SparseEachSplit<SlotSpace, SlotToken<0u64>, SlotToken<2u64>, 0u64, 1u64> =
        |each|::sparse_split_one::<SlotSpace, SlotToken<0u64>, SlotToken<2u64>, 0u64, 1u64, 2u64>(move sp04);
    let { element as extracted2, rest as with_hole } = punched;

    let b0: @SlotToken<0u64> =
        |each|::sparse_borrow_one::<SlotSpace, SlotToken<0u64>, SlotToken<0u64>, 0u64, 1u64, 0u64>(@with_hole);
    let b1: @SlotToken<1u64> =
        |each|::sparse_borrow_one::<SlotSpace, SlotToken<0u64>, SlotToken<1u64>, 0u64, 1u64, 1u64>(@with_hole);
    let b3: @SlotToken<3u64> =
        |each|::sparse_borrow_one::<SlotSpace, SlotToken<0u64>, SlotToken<3u64>, 0u64, 1u64, 3u64>(@with_hole);
    let borrowed_sum: u64 = verify_slot::<0u64>(b0, 0u64) +% verify_slot::<1u64>(b1, 1u64) +% verify_slot::<3u64>(b3, 3u64);

    let re2: |each|::SparseEach<SlotSpace, SlotToken<0u64>, 0u64, 1u64> in |each|::SparseEach::Custody =
        |each|::sparse_from_one::<SlotSpace, SlotToken<0u64>, SlotToken<2u64>, 0u64, 1u64, 2u64>(move extracted2);
    let healed: |each|::SparseEach<SlotSpace, SlotToken<0u64>, 0u64, 1u64> in |each|::SparseEach::Custody =
        |each|::sparse_merge::<SlotSpace, SlotToken<0u64>, 0u64, 1u64>(move with_hole, move re2);
    let back_to_range: |each|::Each<SlotSpace, SlotToken<0u64>, 0u64, 1u64, 0u64, 4u64> in |each|::Each::Custody =
        |each|::sparse_into_range::<SlotSpace, SlotToken<0u64>, 0u64, 1u64, 0u64, 4u64>(move healed);

    let sp_a: |each|::EachParts<SlotSpace, SlotToken<0u64>, 0u64, 1u64, 0u64, 2u64, 4u64> =
        |each|::split::<SlotSpace, SlotToken<0u64>, 0u64, 1u64, 0u64, 4u64, 2u64>(move back_to_range);
    let { left as h02, right as h24 } = sp_a;
    let sp_b: |each|::EachParts<SlotSpace, SlotToken<0u64>, 0u64, 1u64, 0u64, 1u64, 2u64> =
        |each|::split::<SlotSpace, SlotToken<0u64>, 0u64, 1u64, 0u64, 2u64, 1u64>(move h02);
    let { left as f0, right as f1 } = sp_b;
    let sp_c: |each|::EachParts<SlotSpace, SlotToken<0u64>, 0u64, 1u64, 2u64, 3u64, 4u64> =
        |each|::split::<SlotSpace, SlotToken<0u64>, 0u64, 1u64, 2u64, 4u64, 3u64>(move h24);
    let { left as f2, right as f3 } = sp_c;

    let t0: u64 = retire_slot::<0u64>(|each|::into_one::<SlotSpace, SlotToken<0u64>, SlotToken<0u64>, 0u64, 1u64, 0u64, 1u64, 0u64>(move f0));
    let t1: u64 = retire_slot::<1u64>(|each|::into_one::<SlotSpace, SlotToken<0u64>, SlotToken<1u64>, 0u64, 1u64, 1u64, 2u64, 1u64>(move f1));
    let t2: u64 = retire_slot::<2u64>(|each|::into_one::<SlotSpace, SlotToken<0u64>, SlotToken<2u64>, 0u64, 1u64, 2u64, 3u64, 2u64>(move f2));
    let t3: u64 = retire_slot::<3u64>(|each|::into_one::<SlotSpace, SlotToken<0u64>, SlotToken<3u64>, 0u64, 1u64, 3u64, 4u64, 3u64>(move f3));
    let total: u64 = v5 +% retire_slot::<5u64>(move out5) +% retire_slot::<0u64>(move out0) +% borrowed_sum +% t0 +% t1 +% t2 +% t3;
    // 5 + 5 + 0 + (0 + 1 + 3) + (0 + 1 + 2 + 3) = 20.
    transition total == 20u64 {
        true -> {},
        false -> { crash Trap; },
    }
}
"#;
    program::assert_silent_return(source);
}

#[test]
fn core_each_rejects_unsound_custody_and_sparse_violations() {
    // 1. Mutating a lender while its BorrowedRegistration is merged inside EachQuantity.
    // First verify the positive twin passes when mutating AFTER discharging both obligations.
    let mutate_after_discharge = r#"
use {omega}/language/core/memory/each.omg as each;

data PermitUnit {}
data Driver { state: u64; }
data BorrowedRegistration<'driver> [linear, erased] {}

boundary machine register_driver<'driver>(driver: @'driver Driver) -> BorrowedRegistration<'driver>
    reaches none;

boundary machine unregister_driver<'driver>(reg: BorrowedRegistration<'driver>)
    reaches none;

machine legal_mutate_after_discharge() -> u64 {
    mutable driver_a: Driver = Driver { state: 10u64 };
    mutable driver_b: Driver = Driver { state: 20u64 };
    let qa: |each|::EachQuantity<PermitUnit, BorrowedRegistration<'_>, 1u64> in |each|::EachQuantity::Custody =
        |each|::from_one_quantity::<PermitUnit, BorrowedRegistration<'_>>(register_driver(@driver_a));
    let qb: |each|::EachQuantity<PermitUnit, BorrowedRegistration<'_>, 1u64> in |each|::EachQuantity::Custody =
        |each|::from_one_quantity::<PermitUnit, BorrowedRegistration<'_>>(register_driver(@driver_b));
    let q_merged: |each|::EachQuantity<PermitUnit, BorrowedRegistration<'_>, 2u64> in |each|::EachQuantity::Custody =
        |each|::merge_quantity::<PermitUnit, BorrowedRegistration<'_>, 1u64, 1u64, 2u64>(move qa, move qb);
    let q_split: |each|::EachQuantityParts<PermitUnit, BorrowedRegistration<'_>, 1u64, 1u64> =
        |each|::split_quantity::<PermitUnit, BorrowedRegistration<'_>, 2u64, 1u64, 1u64>(move q_merged);
    let { left as r_left, right as r_right } = q_split;
    unregister_driver(|each|::into_one_quantity::<PermitUnit, BorrowedRegistration<'_>, 1u64>(move r_left));
    unregister_driver(|each|::into_one_quantity::<PermitUnit, BorrowedRegistration<'_>, 1u64>(move r_right));
    driver_a.state = 30u64;
    driver_b.state = 40u64;
    driver_a.state +% driver_b.state
}

machine main() {}
"#;
    let (output, report) = program::invoke(
        mutate_after_discharge,
        &[
            "psi",
            "inspect",
            "--machine",
            "legal_mutate_after_discharge",
        ],
    );
    assert!(
        output.status.success(),
        "mutating lenders after discharging merged EachQuantity obligations must succeed: {report}"
    );

    let mutate_merged_lender = r#"
use {omega}/language/core/memory/each.omg as each;

data PermitUnit {}
data Driver { state: u64; }
data BorrowedRegistration<'driver> [linear, erased] {}

boundary machine register_driver<'driver>(driver: @'driver Driver) -> BorrowedRegistration<'driver>
    reaches none;

boundary machine unregister_driver<'driver>(reg: BorrowedRegistration<'driver>)
    reaches none;

machine illegal_mutate_lender() {
    mutable driver_a: Driver = Driver { state: 10u64 };
    mutable driver_b: Driver = Driver { state: 20u64 };
    let qa: |each|::EachQuantity<PermitUnit, BorrowedRegistration<'_>, 1u64> in |each|::EachQuantity::Custody =
        |each|::from_one_quantity::<PermitUnit, BorrowedRegistration<'_>>(register_driver(@driver_a));
    let qb: |each|::EachQuantity<PermitUnit, BorrowedRegistration<'_>, 1u64> in |each|::EachQuantity::Custody =
        |each|::from_one_quantity::<PermitUnit, BorrowedRegistration<'_>>(register_driver(@driver_b));
    let q_merged: |each|::EachQuantity<PermitUnit, BorrowedRegistration<'_>, 2u64> in |each|::EachQuantity::Custody =
        |each|::merge_quantity::<PermitUnit, BorrowedRegistration<'_>, 1u64, 1u64, 2u64>(move qa, move qb);
    driver_b.state = 99u64;
    let q_split: |each|::EachQuantityParts<PermitUnit, BorrowedRegistration<'_>, 1u64, 1u64> =
        |each|::split_quantity::<PermitUnit, BorrowedRegistration<'_>, 2u64, 1u64, 1u64>(move q_merged);
    let { left as r_left, right as r_right } = q_split;
    unregister_driver(|each|::into_one_quantity::<PermitUnit, BorrowedRegistration<'_>, 1u64>(move r_left));
    unregister_driver(|each|::into_one_quantity::<PermitUnit, BorrowedRegistration<'_>, 1u64>(move r_right));
}

machine main() {}
"#;
    let (output, report) = program::invoke(
        mutate_merged_lender,
        &["psi", "inspect", "--machine", "illegal_mutate_lender"],
    );
    assert!(
        !output.status.success(),
        "mutating a lender while its obligation is live in a merged EachQuantity must be rejected: {report}"
    );

    // 2. Non-erased / non-linear obligation type rejected by Stage 05.
    let non_erased_obligation = r#"
use {omega}/language/core/memory/each.omg as each;

data PermitUnit {}
data PlainBox [linear] { value: u64; }

machine illegal_non_erased() {
    let e: |each|::EachQuantity<PermitUnit, PlainBox, 0u64> in |each|::EachQuantity::Custody =
        |each|::empty_quantity::<PermitUnit, PlainBox>();
    |each|::retire_empty_quantity::<PermitUnit, PlainBox, 0u64>(move e);
}

machine main() {}
"#;
    let (output, report) = program::invoke(
        non_erased_obligation,
        &["psi", "inspect", "--machine", "illegal_non_erased"],
    );
    assert!(
        !output.status.success(),
        "non-erased linear type in EachQuantity must be rejected: {report}"
    );

    // 3. Mismatched element index on from_one (inserting handler<99> at index 0 with base=100, stride=4).
    let wrong_element_index = r#"
use {omega}/language/core/memory/each.omg as each;

data IrqSpace {}
data InstalledHandler<index: u64> [linear, erased] {}

machine install_handler<index: u64>() -> InstalledHandler<index>
    reaches none {
    InstalledHandler::<index> {}
}

machine illegal_wrong_index() {
    let h: InstalledHandler<99u64> = install_handler::<99u64>();
    let e: |each|::Each<IrqSpace, InstalledHandler<100u64>, 100u64, 4u64, 0u64, 1u64>
        in |each|::Each::Custody =
        |each|::from_one::<IrqSpace, InstalledHandler<100u64>, InstalledHandler<99u64>, 100u64, 4u64, 0u64, 1u64>(
            move h
        );
    let out: InstalledHandler<100u64> =
        |each|::into_one::<IrqSpace, InstalledHandler<100u64>, InstalledHandler<100u64>, 100u64, 4u64, 0u64, 1u64, 0u64>(
            move e
        );
    let {} = out;
}

machine main() {}
"#;
    let (output, report) = program::invoke(
        wrong_element_index,
        &["psi", "inspect", "--machine", "illegal_wrong_index"],
    );
    assert!(
        !output.status.success(),
        "inserting element with wrong value index into Each must be rejected: {report}"
    );

    // 4. Sparse duplicate merge {0} U {0} must be rejected.
    let sparse_duplicate_merge = r#"
use {omega}/language/core/memory/each.omg as each;

data SlotSpace {}
data SlotToken<index: u64> [linear, erased] {}

machine mint_slot<index: u64>() -> SlotToken<index>
    reaches none {
    SlotToken::<index> {}
}

machine illegal_sparse_dup() {
    let a: |each|::SparseEach<SlotSpace, SlotToken<0u64>, 0u64, 1u64> in |each|::SparseEach::Custody =
        |each|::sparse_from_one::<SlotSpace, SlotToken<0u64>, SlotToken<0u64>, 0u64, 1u64, 0u64>(mint_slot::<0u64>());
    let b: |each|::SparseEach<SlotSpace, SlotToken<0u64>, 0u64, 1u64> in |each|::SparseEach::Custody =
        |each|::sparse_from_one::<SlotSpace, SlotToken<0u64>, SlotToken<0u64>, 0u64, 1u64, 0u64>(mint_slot::<0u64>());
    let merged: |each|::SparseEach<SlotSpace, SlotToken<0u64>, 0u64, 1u64> in |each|::SparseEach::Custody =
        |each|::sparse_merge::<SlotSpace, SlotToken<0u64>, 0u64, 1u64>(move a, move b);
    let sp: |each|::SparseEachSplit<SlotSpace, SlotToken<0u64>, SlotToken<0u64>, 0u64, 1u64> =
        |each|::sparse_split_one::<SlotSpace, SlotToken<0u64>, SlotToken<0u64>, 0u64, 1u64, 0u64>(move merged);
    let { element as e0, rest as r0 } = sp;
    let {} = e0;
    |each|::sparse_retire_empty::<SlotSpace, SlotToken<0u64>, 0u64, 1u64>(move r0);
}

machine main() {}
"#;
    let (output, report) = program::invoke(
        sparse_duplicate_merge,
        &["psi", "inspect", "--machine", "illegal_sparse_dup"],
    );
    assert!(
        !output.status.success() && report.contains("disjointness of sparse custody domains"),
        "merging duplicate sparse indices {{0}} U {{0}} must be rejected for disjointness: {report}"
    );

    // 5. Borrowing a punched hole in SparseEach must be rejected.
    let sparse_borrow_hole = r#"
use {omega}/language/core/memory/each.omg as each;

data SlotSpace {}
data SlotToken<index: u64> [linear, erased] {}

machine mint_slot<index: u64>() -> SlotToken<index>
    reaches none {
    SlotToken::<index> {}
}

machine illegal_sparse_hole_borrow() {
    let r0: |each|::Each<SlotSpace, SlotToken<0u64>, 0u64, 1u64, 0u64, 1u64> in |each|::Each::Custody =
        |each|::from_one::<SlotSpace, SlotToken<0u64>, SlotToken<0u64>, 0u64, 1u64, 0u64, 1u64>(mint_slot::<0u64>());
    let r1: |each|::Each<SlotSpace, SlotToken<0u64>, 0u64, 1u64, 1u64, 2u64> in |each|::Each::Custody =
        |each|::from_one::<SlotSpace, SlotToken<0u64>, SlotToken<1u64>, 0u64, 1u64, 1u64, 2u64>(mint_slot::<1u64>());
    let r02: |each|::Each<SlotSpace, SlotToken<0u64>, 0u64, 1u64, 0u64, 2u64> in |each|::Each::Custody =
        |each|::merge::<SlotSpace, SlotToken<0u64>, 0u64, 1u64, 0u64, 1u64, 1u64, 2u64, 0u64, 2u64>(move r0, move r1);
    let sp02: |each|::SparseEach<SlotSpace, SlotToken<0u64>, 0u64, 1u64> in |each|::SparseEach::Custody =
        |each|::sparse_from_range::<SlotSpace, SlotToken<0u64>, 0u64, 1u64, 0u64, 2u64>(move r02);
    let punched: |each|::SparseEachSplit<SlotSpace, SlotToken<0u64>, SlotToken<0u64>, 0u64, 1u64> =
        |each|::sparse_split_one::<SlotSpace, SlotToken<0u64>, SlotToken<0u64>, 0u64, 1u64, 0u64>(move sp02);
    let { element as out0, rest as only1 } = punched;
    let _bad: @SlotToken<0u64> =
        |each|::sparse_borrow_one::<SlotSpace, SlotToken<0u64>, SlotToken<0u64>, 0u64, 1u64, 0u64>(@only1);
    let {} = out0;
    let sp1: |each|::SparseEachSplit<SlotSpace, SlotToken<0u64>, SlotToken<1u64>, 0u64, 1u64> =
        |each|::sparse_split_one::<SlotSpace, SlotToken<0u64>, SlotToken<1u64>, 0u64, 1u64, 1u64>(move only1);
    let { element as out1, rest as empty } = sp1;
    let {} = out1;
    |each|::sparse_retire_empty::<SlotSpace, SlotToken<0u64>, 0u64, 1u64>(move empty);
}

machine main() {}
"#;
    let (output, report) = program::invoke(
        sparse_borrow_hole,
        &["psi", "inspect", "--machine", "illegal_sparse_hole_borrow"],
    );
    assert!(
        !output.status.success() && report.contains("belongs to the sparse custody domain"),
        "borrowing a punched hole in SparseEach must be rejected for membership: {report}"
    );

    // 6. Calling sparse_into_range while a hole is still missing must be rejected.
    let sparse_into_range_with_hole = r#"
use {omega}/language/core/memory/each.omg as each;

data SlotSpace {}
data SlotToken<index: u64> [linear, erased] {}

machine mint_slot<index: u64>() -> SlotToken<index>
    reaches none {
    SlotToken::<index> {}
}

machine illegal_sparse_coalesce_with_hole() {
    let s0: |each|::SparseEach<SlotSpace, SlotToken<0u64>, 0u64, 1u64> in |each|::SparseEach::Custody =
        |each|::sparse_from_one::<SlotSpace, SlotToken<0u64>, SlotToken<0u64>, 0u64, 1u64, 0u64>(mint_slot::<0u64>());
    let s2: |each|::SparseEach<SlotSpace, SlotToken<0u64>, 0u64, 1u64> in |each|::SparseEach::Custody =
        |each|::sparse_from_one::<SlotSpace, SlotToken<0u64>, SlotToken<2u64>, 0u64, 1u64, 2u64>(mint_slot::<2u64>());
    let s02: |each|::SparseEach<SlotSpace, SlotToken<0u64>, 0u64, 1u64> in |each|::SparseEach::Custody =
        |each|::sparse_merge::<SlotSpace, SlotToken<0u64>, 0u64, 1u64>(move s0, move s2);
    let forged: |each|::Each<SlotSpace, SlotToken<0u64>, 0u64, 1u64, 0u64, 3u64> in |each|::Each::Custody =
        |each|::sparse_into_range::<SlotSpace, SlotToken<0u64>, 0u64, 1u64, 0u64, 3u64>(move s02);
    let sp_a: |each|::EachParts<SlotSpace, SlotToken<0u64>, 0u64, 1u64, 0u64, 1u64, 3u64> =
        |each|::split::<SlotSpace, SlotToken<0u64>, 0u64, 1u64, 0u64, 3u64, 1u64>(move forged);
    let { left as p0, right as p13 } = sp_a;
    let sp_b: |each|::EachParts<SlotSpace, SlotToken<0u64>, 0u64, 1u64, 1u64, 2u64, 3u64> =
        |each|::split::<SlotSpace, SlotToken<0u64>, 0u64, 1u64, 1u64, 3u64, 2u64>(move p13);
    let { left as p1, right as p2 } = sp_b;
    let {} = |each|::into_one::<SlotSpace, SlotToken<0u64>, SlotToken<0u64>, 0u64, 1u64, 0u64, 1u64, 0u64>(move p0);
    let {} = |each|::into_one::<SlotSpace, SlotToken<0u64>, SlotToken<1u64>, 0u64, 1u64, 1u64, 2u64, 1u64>(move p1);
    let {} = |each|::into_one::<SlotSpace, SlotToken<0u64>, SlotToken<2u64>, 0u64, 1u64, 2u64, 3u64, 2u64>(move p2);
}

machine main() {}
"#;
    let (output, report) = program::invoke(
        sparse_into_range_with_hole,
        &[
            "psi",
            "inspect",
            "--machine",
            "illegal_sparse_coalesce_with_hole",
        ],
    );
    assert!(
        !output.status.success() && report.contains("coalesces to target range"),
        "coalescing {{0}} U {{2}} into [0, 3) with hole 1 missing must be rejected for coalescing: {report}"
    );

    // 7. Retiring a non-empty SparseEach must be rejected.
    let sparse_retire_non_empty = r#"
use {omega}/language/core/memory/each.omg as each;

data SlotSpace {}
data SlotToken<index: u64> [linear, erased] {}

machine mint_slot<index: u64>() -> SlotToken<index>
    reaches none {
    SlotToken::<index> {}
}

machine illegal_sparse_retire() {
    let s0: |each|::SparseEach<SlotSpace, SlotToken<0u64>, 0u64, 1u64> in |each|::SparseEach::Custody =
        |each|::sparse_from_one::<SlotSpace, SlotToken<0u64>, SlotToken<0u64>, 0u64, 1u64, 0u64>(mint_slot::<0u64>());
    |each|::sparse_retire_empty::<SlotSpace, SlotToken<0u64>, 0u64, 1u64>(move s0);
}

machine main() {}
"#;
    let (output, report) = program::invoke(
        sparse_retire_non_empty,
        &["psi", "inspect", "--machine", "illegal_sparse_retire"],
    );
    assert!(
        !output.status.success() && report.contains("sparse custody domain is empty"),
        "retiring non-empty SparseEach must be rejected for emptiness: {report}"
    );

    // 8. Inserting an unqualified Resident into EachAt<..., Resident in Live<Movable>> must be rejected.
    let unqualified_resident_mismatch = r#"
use {omega}/language/core/memory/each.omg as each;
use {omega}/language/core/memory/region.omg as region;
use {omega}/language/core/memory/resident.omg as resident;

data SlotSpace {}

machine illegal_unqualified_insert<base: address>(
    unqualified: |resident|::Resident<|region|::ActiveVirtual, |region|::Access::ReadWrite, u64, base>
) {
    let e: |each|::EachAt<
        SlotSpace,
        |resident|::Resident<|region|::ActiveVirtual, |region|::Access::ReadWrite, u64, base>
            in |resident|::Resident::Live<|resident|::Movable>,
        base,
        8u64,
        0u64,
        1u64
    > in |each|::EachAt::Custody = |each|::from_one_at::<
        SlotSpace,
        |resident|::Resident<|region|::ActiveVirtual, |region|::Access::ReadWrite, u64, base>
            in |resident|::Resident::Live<|resident|::Movable>,
        |resident|::Resident<|region|::ActiveVirtual, |region|::Access::ReadWrite, u64, base>,
        base,
        8u64,
        0u64,
        1u64
    >(move unqualified);
    let out: |resident|::Resident<|region|::ActiveVirtual, |region|::Access::ReadWrite, u64, base>
        in |resident|::Resident::Live<|resident|::Movable> =
        |each|::into_one_at::<
            SlotSpace,
            |resident|::Resident<|region|::ActiveVirtual, |region|::Access::ReadWrite, u64, base>
                in |resident|::Resident::Live<|resident|::Movable>,
            |resident|::Resident<|region|::ActiveVirtual, |region|::Access::ReadWrite, u64, base>
                in |resident|::Resident::Live<|resident|::Movable>,
            base,
            8u64,
            0u64,
            1u64,
            0u64
        >(move e);
    let {} = out;
}

machine main() {}
"#;
    let (output, report) = program::invoke(
        unqualified_resident_mismatch,
        &["psi", "inspect", "--machine", "illegal_unqualified_insert"],
    );
    assert!(
        !output.status.success(),
        "inserting unqualified Resident into EachAt requiring Live<Movable> must be rejected: {report}"
    );
}
