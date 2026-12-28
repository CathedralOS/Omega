// End-to-end integration tests (Psi + native execution and compile-time
// negative twins) for bundled `core/memory/resident.omg`:
// `Resident`, `Live<Movable>`/`Live<Pinned>`, `pin_resident`, `MovedOut`,
// `PinnedMut`, `PinnedMutAccess`, `pinned_address`, `pinned_as_ref`,
// `pinned_field_mut`, `initialize`/`initialize_in`,
// `initialize_in_place`/`initialize_in_place_in`, `move_out`/`move_out_in`,
// `destroy_in_place`/`destroy_in_place_in`, `borrow_resident[_in]`,
// `borrow_resident_mut[_in]`, `borrow_pinned_mut[_in]`, and
// `with_stack_region`.

use crate::program;

#[test]
fn single_cell_scalar_and_struct_roundtrip_run_natively_and_in_psi() {
    let source = r#"
use {omega}/language/core/memory/region.omg as region;
use {omega}/language/core/memory/resident.omg as resident;

data Pair {
    left: u64;
    right: u64;
}

data Empty {}

machine read_pair_and_byte<base: address, rest_addr: address>(
    pair_addr: address,
    pair_res: @|resident|::Resident<|region|::ActiveVirtual, |region|::Access::ReadWrite, Pair, base> in |resident|::Resident::Live<|resident|::Movable>,
    rest_runtime: address,
    byte_res: @|resident|::Resident<|region|::ActiveVirtual, |region|::Access::ReadWrite, u8, rest_addr> in |resident|::Resident::Live<|resident|::Movable>
) -> u64
    requires pair_addr == base, rest_runtime == rest_addr
    reaches none {
    let pair_view: @Pair = |resident|::borrow_resident::<|region|::Access::ReadWrite, |resident|::Movable, Pair, base>(pair_addr, pair_res);
    let byte_view: @u8 = |resident|::borrow_resident::<|region|::Access::ReadWrite, |resident|::Movable, u8, rest_addr>(rest_runtime, byte_res);
    pair_view.left +% pair_view.right +% ($byte_view as u64)
}

machine mutate_pair_and_byte<base: address, rest_addr: address>(
    pair_addr: address,
    pair_res: @mutable |resident|::Resident<|region|::ActiveVirtual, |region|::Access::ReadWrite, Pair, base>
        in |resident|::Resident::Live<|resident|::Movable>,
    rest_runtime: address,
    byte_res: @mutable |resident|::Resident<|region|::ActiveVirtual, |region|::Access::ReadWrite, u8, rest_addr>
        in |resident|::Resident::Live<|resident|::Movable>
)
    requires pair_addr == base, rest_runtime == rest_addr
    reaches none {
    let pair_mut: @mutable Pair = |resident|::borrow_resident_mut::<Pair, base>(pair_addr, pair_res);
    pair_mut.left = 30u64;
    pair_mut.right = 40u64;
    let byte_mut: @mutable u8 = |resident|::borrow_resident_mut::<u8, rest_addr>(rest_runtime, byte_res);
    $byte_mut = 200u8;
}

machine read_u64_cell<base: address>(
    cell_addr: address,
    cell_res: @|resident|::Resident<|region|::ActiveVirtual, |region|::Access::ReadWrite, u64, base>
        in |resident|::Resident::Live<|resident|::Movable>
) -> u64
    requires cell_addr == base
    reaches none {
    let view: @u64 = |resident|::borrow_resident::<|region|::Access::ReadWrite, |resident|::Movable, u64, base>(cell_addr, cell_res);
    $view
}

machine write_u64_cell<base: address>(
    cell_addr: address,
    cell_res: @mutable |resident|::Resident<|region|::ActiveVirtual, |region|::Access::ReadWrite, u64, base>
        in |resident|::Resident::Live<|resident|::Movable>,
    next: u64
)
    requires cell_addr == base
    reaches none {
    let view: @mutable u64 = |resident|::borrow_resident_mut::<u64, base>(cell_addr, cell_res);
    $view = next;
}

RoundtripScope satisfies |resident|::StackRegionScope<64, Empty, u64> {
    machine run<base: address>(
        runtime_base: address,
        reg: |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::UnknownFill, base, 64u64>
            in |region|::Region::Backed & |region|::Region::Vacant,
        context: Empty
    ) -> |resident|::StackRegionReturn<base, 64u64, u64>
        requires runtime_base == base, embed(base) % 8 == 0
        reaches none {
        // Split 64-byte stack region into [0..16) for `Pair`, [16..17) for `u8`, [17..64) tail.
        let pair_addr: address = runtime_base;
        let rest_addr: address = runtime_base + 16u64;
        let parts_a: |region|::VacantRegionParts<
            |region|::ActiveVirtual,
            |region|::Access::ReadWrite,
            |region|::UnknownFill,
            base,
            16u64,
            rest_addr,
            48u64
        > = |region|::split_vacant::<
            |region|::ActiveVirtual,
            |region|::Access::ReadWrite,
            |region|::UnknownFill,
            base,
            64u64,
            16u64,
            rest_addr,
            48u64
        >(move reg);
        let { left as pair_reg, right as rest_reg } = parts_a;

        let tail_addr: address = rest_addr + 1u64;
        let parts_b: |region|::VacantRegionParts<
            |region|::ActiveVirtual,
            |region|::Access::ReadWrite,
            |region|::UnknownFill,
            rest_addr,
            1u64,
            tail_addr,
            47u64
        > = |region|::split_vacant::<
            |region|::ActiveVirtual,
            |region|::Access::ReadWrite,
            |region|::UnknownFill,
            rest_addr,
            48u64,
            1u64,
            tail_addr,
            47u64
        >(move rest_reg);
        let { left as byte_reg, right as tail_reg } = parts_b;

        // Initialize struct cell and scalar byte cell simultaneously.
        mutable pair_res: |resident|::Resident<|region|::ActiveVirtual, |region|::Access::ReadWrite, Pair, base>
            in |resident|::Resident::Live<|resident|::Movable> =
            |resident|::initialize::<|region|::UnknownFill, Pair, base, 16u64>(
                pair_addr,
                move pair_reg,
                Pair { left: 10u64, right: 20u64 }
            );
        mutable byte_res: |resident|::Resident<|region|::ActiveVirtual, |region|::Access::ReadWrite, u8, rest_addr>
            in |resident|::Resident::Live<|resident|::Movable> =
            |resident|::initialize::<|region|::UnknownFill, u8, rest_addr, 1u64>(
                rest_addr,
                move byte_reg,
                100u8
            );

        // Shared borrow observes initial values.
        let initial_sum: u64 = read_pair_and_byte::<base, rest_addr>(
            pair_addr,
            @pair_res,
            rest_addr,
            @byte_res
        );

        // Mutable borrow updates both cells in place.
        mutate_pair_and_byte::<base, rest_addr>(
            pair_addr,
            @mutable pair_res,
            rest_addr,
            @mutable byte_res
        );

        // Move out both cells and recover vacant backing.
        let moved_pair: |resident|::MovedOut<|region|::ActiveVirtual, Pair, base, 16u64> =
            |resident|::move_out::<Pair, base, 16u64>(pair_addr, move pair_res);
        let { value as out_pair, vacated as vacated_pair } = moved_pair;

        let moved_byte: |resident|::MovedOut<|region|::ActiveVirtual, u8, rest_addr, 1u64> =
            |resident|::move_out::<u8, rest_addr, 1u64>(rest_addr, move byte_res);
        let { value as out_byte, vacated as vacated_byte } = moved_byte;

        // Reuse the vacated 16-byte prefix at `base` to roundtrip an aligned `u64` scalar cell.
        let mid_addr: address = runtime_base + 8u64;
        let parts_u64: |region|::VacantRegionParts<
            |region|::ActiveVirtual,
            |region|::Access::ReadWrite,
            |region|::UnknownFill,
            base,
            8u64,
            mid_addr,
            8u64
        > = |region|::split_vacant::<
            |region|::ActiveVirtual,
            |region|::Access::ReadWrite,
            |region|::UnknownFill,
            base,
            16u64,
            8u64,
            mid_addr,
            8u64
        >(move vacated_pair);
        let { left as u64_reg, right as u64_tail } = parts_u64;

        mutable u64_res: |resident|::Resident<|region|::ActiveVirtual, |region|::Access::ReadWrite, u64, base>
            in |resident|::Resident::Live<|resident|::Movable> =
            |resident|::initialize::<|region|::UnknownFill, u64, base, 8u64>(
                pair_addr,
                move u64_reg,
                50u64
            );
        let u64_before: u64 = read_u64_cell::<base>(pair_addr, @u64_res);
        write_u64_cell::<base>(pair_addr, @mutable u64_res, 60u64);
        let moved_u64: |resident|::MovedOut<|region|::ActiveVirtual, u64, base, 8u64> =
            |resident|::move_out::<u64, base, 8u64>(pair_addr, move u64_res);
        let { value as out_u64, vacated as vacated_u64 } = moved_u64;

        let merged_prefix: |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::UnknownFill, base, 16u64>
            in |region|::Region::Backed & |region|::Region::Vacant =
            |region|::merge_vacant::<
                |region|::ActiveVirtual,
                |region|::Access::ReadWrite,
                |region|::UnknownFill,
                base,
                8u64,
                mid_addr,
                8u64,
                base,
                16u64
            >(move vacated_u64, move u64_tail);

        let merged_rest: |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::UnknownFill, rest_addr, 48u64>
            in |region|::Region::Backed & |region|::Region::Vacant =
            |region|::merge_vacant::<
                |region|::ActiveVirtual,
                |region|::Access::ReadWrite,
                |region|::UnknownFill,
                rest_addr,
                1u64,
                tail_addr,
                47u64,
                rest_addr,
                48u64
            >(move vacated_byte, move tail_reg);

        let merged_all: |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::UnknownFill, base, 64u64>
            in |region|::Region::Backed & |region|::Region::Vacant =
            |region|::merge_vacant::<
                |region|::ActiveVirtual,
                |region|::Access::ReadWrite,
                |region|::UnknownFill,
                base,
                16u64,
                rest_addr,
                48u64,
                base,
                64u64
            >(move merged_prefix, move merged_rest);

        let {} = context;
        let result: |resident|::StackRegionReturn<base, 64u64, u64> =
            |resident|::StackRegionReturn {
                region: move merged_all,
                output: initial_sum +% out_pair.left +% out_pair.right +% (out_byte as u64) +% u64_before +% out_u64,
            };
        result
    }
}

machine main() crashes? Trap {
    mutable storage: [u64; 8] = [0u64, 0u64, 0u64, 0u64, 0u64, 0u64, 0u64, 0u64];
    let total: u64 = |resident|::with_stack_region::<8, 64, Empty, u64, RoundtripScope>(
        @mutable storage,
        Empty {}
    );
    // initial_sum (10 + 20 + 100 = 130) + out_pair (30 + 40 = 70) + out_byte (200) + u64 (50 + 60 = 110) = 510.
    transition total == 510u64 {
        true -> {},
        false -> { crash Trap; },
    }
}
"#;
    program::assert_silent_return(source);
}

#[test]
fn pinned_linear_lifecycle_and_field_projection_run_natively_and_in_psi() {
    let source = r#"
use {omega}/language/core/memory/region.omg as region;
use {omega}/language/core/memory/resident.omg as resident;
use {omega}/language/core/types/reflect.omg as reflect;

data Empty {}

data PinnedNode [linear] {
    self_addr: address;
    value: u64;
    tag: u64;
}

NodeInit satisfies |resident|::InPlaceInitializer<PinnedNode, u64> {
    machine construct(slot_address: address, seed: u64) -> PinnedNode
        reaches none {
        PinnedNode {
            self_addr: slot_address,
            value: seed,
            tag: 7u64,
        }
    }
}

NodeDestroy satisfies |resident|::InPlaceDestructor<PinnedNode, Empty> {
    machine destroy(slot_address: address, node: PinnedNode, context: Empty)
        reaches none {
        let { self_addr, value, tag } = node;
        let {} = context;
        let _keep: u64 = value +% tag;
        let _addr: address = self_addr;
        let _slot: address = slot_address;
    }
}

machine read_pinned_node<base: address>(
    runtime_base: address,
    res: @|resident|::Resident<|region|::ActiveVirtual, |region|::Access::ReadWrite, PinnedNode, base>
        in |resident|::Resident::Live<|resident|::Pinned>
) -> u64
    requires runtime_base == base
    reaches none {
    let node_view: @PinnedNode = |resident|::borrow_resident::<|region|::Access::ReadWrite, |resident|::Pinned, PinnedNode, base>(runtime_base, res);
    transition node_view.self_addr == runtime_base {
        true -> node_view.value +% node_view.tag,
        false -> 0u64,
    }
}

machine set_node_value<'view>(
    pin_view: @mutable |resident|::PinnedMut<'view, PinnedNode> in |resident|::PinnedMut::Valid,
    next_value: u64
)
    reaches none {
    let value_ref: @mutable u64 = |resident|::pinned_field_mut::<PinnedNode, u64>(
        pin_view,
        |reflect|::field(PinnedNode::value)
    );
    $value_ref = next_value;
}

machine set_node_tag<'view>(
    pin_view: @mutable |resident|::PinnedMut<'view, PinnedNode> in |resident|::PinnedMut::Valid,
    next_tag: u64
)
    reaches none {
    let tag_ref: @mutable u64 = |resident|::pinned_field_mut::<PinnedNode, u64>(
        pin_view,
        |reflect|::field(PinnedNode::tag)
    );
    $tag_ref = next_tag;
}

machine mutate_pinned_node<base: address>(
    runtime_base: address,
    res: @mutable |resident|::Resident<|region|::ActiveVirtual, |region|::Access::ReadWrite, PinnedNode, base>
        in |resident|::Resident::Live<|resident|::Pinned>
) -> u64
    requires runtime_base == base
    reaches none {
    mutable pin_view: |resident|::PinnedMut<'_, PinnedNode> in |resident|::PinnedMut::Valid =
        |resident|::borrow_pinned_mut::<|resident|::Pinned, PinnedNode, base>(runtime_base, res);
    let addr_ok: bool8 = |resident|::pinned_address(@pin_view) == runtime_base;
    set_node_value(@mutable pin_view, 250u64);
    set_node_tag(@mutable pin_view, 42u64);
    let observed: @PinnedNode = |resident|::pinned_as_ref(@pin_view);
    transition addr_ok && observed.self_addr == runtime_base {
        true -> observed.value +% observed.tag,
        false -> 0u64,
    }
}

PinnedScope satisfies |resident|::StackRegionScope<24, u64, u64> {
    machine run<base: address>(
        runtime_base: address,
        reg: |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::UnknownFill, base, 24u64>
            in |region|::Region::Backed & |region|::Region::Vacant,
        seed: u64
    ) -> |resident|::StackRegionReturn<base, 24u64, u64>
        requires runtime_base == base, embed(base) % 8 == 0
        reaches none {
        let outcome: |resident|::StackRegionReturn<base, 24u64, u64> = match size_of::<PinnedNode>() == 24u64 && align_of::<PinnedNode>() == 8u64 {
            false -> {
                let result: |resident|::StackRegionReturn<base, 24u64, u64> =
                    |resident|::StackRegionReturn {
                        region: move reg,
                        output: 0u64,
                    };
                result
            },
            true -> {
                mutable res: |resident|::Resident<|region|::ActiveVirtual, |region|::Access::ReadWrite, PinnedNode, base>
                    in |resident|::Resident::Live<|resident|::Pinned> =
                    |resident|::initialize_in_place::<|region|::UnknownFill, PinnedNode, u64, NodeInit, base, 24u64>(
                        runtime_base,
                        move reg,
                        seed
                    );

                let before: u64 = read_pinned_node::<base>(runtime_base, @res);
                let after: u64 = mutate_pinned_node::<base>(runtime_base, @mutable res);

                let vacated: |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::UnknownFill, base, 24u64>
                    in |region|::Region::Backed & |region|::Region::Vacant =
                    |resident|::destroy_in_place::<|resident|::Pinned, PinnedNode, Empty, NodeDestroy, base, 24u64>(
                        runtime_base,
                        move res,
                        Empty {}
                    );

                let result: |resident|::StackRegionReturn<base, 24u64, u64> =
                    |resident|::StackRegionReturn {
                        region: move vacated,
                        output: before +% after,
                    };
                result
            },
        };
        outcome
    }
}

machine main() crashes? Trap {
    mutable storage: [u64; 3] = [0u64, 0u64, 0u64];
    let total: u64 = |resident|::with_stack_region::<3, 24, u64, u64, PinnedScope>(
        @mutable storage,
        100u64
    );
    // before (100 + 7 = 107) + after (250 + 42 = 292) = 399.
    transition total == 399u64 {
        true -> {},
        false -> { crash Trap; },
    }
}
"#;
    program::assert_silent_return(source);
}

#[test]
fn pin_resident_one_way_transition_runs_natively_and_in_psi() {
    let source = r#"
use {omega}/language/core/memory/region.omg as region;
use {omega}/language/core/memory/resident.omg as resident;
use {omega}/language/core/types/reflect.omg as reflect;

data Empty {}

data Boxed {
    count: u64;
}

BoxedDestroy satisfies |resident|::InPlaceDestructor<Boxed, Empty> {
    machine destroy(slot_address: address, value: Boxed, context: Empty)
        reaches none {
        let {} = context;
        let _s: address = slot_address;
        let _c: u64 = value.count;
    }
}

machine set_movable_boxed<base: address>(
    runtime_base: address,
    res: @mutable |resident|::Resident<|region|::ActiveVirtual, |region|::Access::ReadWrite, Boxed, base>
        in |resident|::Resident::Live<|resident|::Movable>
)
    requires runtime_base == base
    reaches none {
    let boxed_mut: @mutable Boxed = |resident|::borrow_resident_mut::<Boxed, base>(runtime_base, res);
    boxed_mut.count = 22u64;
}

machine add_pinned_boxed<'view>(
    pin_view: @mutable |resident|::PinnedMut<'view, Boxed> in |resident|::PinnedMut::Valid
)
    reaches none {
    let count_ref: @mutable u64 = |resident|::pinned_field_mut::<Boxed, u64>(
        pin_view,
        |reflect|::field(Boxed::count)
    );
    $count_ref = $count_ref +% 33u64;
}

machine bump_pinned_boxed<base: address>(
    runtime_base: address,
    res: @mutable |resident|::Resident<|region|::ActiveVirtual, |region|::Access::ReadWrite, Boxed, base>
        in |resident|::Resident::Live<|resident|::Pinned>
) -> u64
    requires runtime_base == base
    reaches none {
    mutable pin_view: |resident|::PinnedMut<'_, Boxed> in |resident|::PinnedMut::Valid =
        |resident|::borrow_pinned_mut::<|resident|::Pinned, Boxed, base>(runtime_base, res);
    add_pinned_boxed(@mutable pin_view);
    let observed: @Boxed = |resident|::pinned_as_ref(@pin_view);
    observed.count
}

PinScope satisfies |resident|::StackRegionScope<8, Empty, u64> {
    machine run<base: address>(
        runtime_base: address,
        reg: |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::UnknownFill, base, 8u64>
            in |region|::Region::Backed & |region|::Region::Vacant,
        context: Empty
    ) -> |resident|::StackRegionReturn<base, 8u64, u64>
        requires runtime_base == base, embed(base) % 8 == 0
        reaches none {
        let outcome: |resident|::StackRegionReturn<base, 8u64, u64> = match size_of::<Boxed>() == 8u64 && align_of::<Boxed>() == 8u64 {
            false -> {
                let {} = context;
                let result: |resident|::StackRegionReturn<base, 8u64, u64> =
                    |resident|::StackRegionReturn {
                        region: move reg,
                        output: 0u64,
                    };
                result
            },
            true -> {
                mutable movable_res: |resident|::Resident<|region|::ActiveVirtual, |region|::Access::ReadWrite, Boxed, base>
                    in |resident|::Resident::Live<|resident|::Movable> =
                    |resident|::initialize::<|region|::UnknownFill, Boxed, base, 8u64>(
                        runtime_base,
                        move reg,
                        Boxed { count: 11u64 }
                    );
                set_movable_boxed::<base>(runtime_base, @mutable movable_res);
                mutable pinned_res: |resident|::Resident<|region|::ActiveVirtual, |region|::Access::ReadWrite, Boxed, base>
                    in |resident|::Resident::Live<|resident|::Pinned> =
                    |resident|::pin_resident::<|region|::ActiveVirtual, |region|::Access::ReadWrite, Boxed, base>(move movable_res);
                let final_count: u64 = bump_pinned_boxed::<base>(runtime_base, @mutable pinned_res);
                let vacated: |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::UnknownFill, base, 8u64>
                    in |region|::Region::Backed & |region|::Region::Vacant =
                    |resident|::destroy_in_place::<|resident|::Pinned, Boxed, Empty, BoxedDestroy, base, 8u64>(
                        runtime_base,
                        move pinned_res,
                        Empty {}
                    );
                let {} = context;
                let result: |resident|::StackRegionReturn<base, 8u64, u64> =
                    |resident|::StackRegionReturn {
                        region: move vacated,
                        output: final_count,
                    };
                result
            },
        };
        outcome
    }
}

machine main() crashes? Trap {
    mutable storage: [u64; 1] = [0u64];
    let total: u64 = |resident|::with_stack_region::<1, 8, Empty, u64, PinScope>(
        @mutable storage,
        Empty {}
    );
    transition total == 55u64 {
        true -> {},
        false -> { crash Trap; },
    }
}
"#;
    program::assert_silent_return(source);
}

#[test]
fn pinned_resident_refuses_borrow_resident_mut_and_move_out() {
    let borrow_mut_on_pinned = r#"
use {omega}/language/core/memory/region.omg as region;
use {omega}/language/core/memory/resident.omg as resident;

data PinnedCell [linear] {
    addr: address;
    res [erased]: |resident|::Resident<|region|::ActiveVirtual, |region|::Access::ReadWrite, u64, addr>
        in |resident|::Resident::Live<|resident|::Pinned>;
}

machine illegal_mut_borrow(cell: @mutable PinnedCell) -> u64 {
    let m: @mutable u64 = |resident|::borrow_resident_mut::<u64, cell.addr>(cell.addr, @mutable cell.res);
    $m
}

machine main() {}
"#;
    let (output, report) = program::invoke(
        borrow_mut_on_pinned,
        &["psi", "inspect", "--machine", "illegal_mut_borrow"],
    );
    assert!(
        !output.status.success(),
        "borrow_resident_mut on Pinned resident must be rejected: {report}"
    );

    let move_out_on_pinned = r#"
use {omega}/language/core/memory/region.omg as region;
use {omega}/language/core/memory/resident.omg as resident;

data PinnedCell [linear] {
    addr: address;
    res [erased]: |resident|::Resident<|region|::ActiveVirtual, |region|::Access::ReadWrite, u64, addr>
        in |resident|::Resident::Live<|resident|::Pinned>;
}

data VacatedCell [linear] {
    addr: address;
    value: u64;
    vacated [erased]: |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::UnknownFill, addr, 8u64>
        in |region|::Region::Backed & |region|::Region::Vacant;
}

machine illegal_move_out(cell: PinnedCell) -> VacatedCell
    requires |region|::no_wrap(cell.addr, 8u64) {
    let { addr, res } = cell;
    let moved: |resident|::MovedOut<|region|::ActiveVirtual, u64, addr, 8u64> =
        |resident|::move_out::<u64, addr, 8u64>(addr, move res);
    let { value, vacated } = moved;
    VacatedCell { addr: addr, value: value, vacated: move vacated }
}

machine main() {}
"#;
    let (output, report) = program::invoke(
        move_out_on_pinned,
        &["psi", "inspect", "--machine", "illegal_move_out"],
    );
    assert!(
        !output.status.success(),
        "move_out on Pinned resident must be rejected: {report}"
    );
}

#[test]
fn pinned_mut_refuses_forgery_addr_mutation_and_wrong_field_projection() {
    let forge_valid = r#"
use {omega}/language/core/memory/resident.omg as resident;

machine forge<'view>() -> |resident|::PinnedMut<'view, u64> in |resident|::PinnedMut::Valid {
    let fake: |resident|::PinnedMut<'view, u64> = |resident|::PinnedMut { addr: 4096 };
    fake as + |resident|::PinnedMut::Valid
}

machine main() {}
"#;
    let (output, report) = program::invoke(forge_valid, &["psi", "inspect", "--machine", "forge"]);
    assert!(
        !output.status.success(),
        "forging PinnedMut::Valid must be rejected: {report}"
    );

    let mutate_address = r#"
use {omega}/language/core/memory/resident.omg as resident;

machine tamper<'view>(pinned: @mutable |resident|::PinnedMut<'view, u64> in |resident|::PinnedMut::Valid) {
    pinned.addr = 0;
}

machine main() {}
"#;
    let (output, report) =
        program::invoke(mutate_address, &["psi", "inspect", "--machine", "tamper"]);
    assert!(
        !output.status.success(),
        "mutating PinnedMut.addr must be rejected by PinnedMutAccess: {report}"
    );

    let wrong_field_type = r#"
use {omega}/language/core/memory/resident.omg as resident;
use {omega}/language/core/types/reflect.omg as reflect;

data Pair {
    left: u64;
    right: u32;
}

machine bad_field_type<'view>(
    pinned: @mutable |resident|::PinnedMut<'view, Pair> in |resident|::PinnedMut::Valid
) -> u32 {
    let r: @mutable u32 = |resident|::pinned_field_mut::<Pair, u32>(
        pinned,
        |reflect|::field(Pair::left)
    );
    $r
}

machine main() {}
"#;
    let (output, report) = program::invoke(
        wrong_field_type,
        &["psi", "inspect", "--machine", "bad_field_type"],
    );
    assert!(
        !output.status.success(),
        "pinned_field_mut with mismatched Field type must be rejected: {report}"
    );

    let wrong_owner = r#"
use {omega}/language/core/memory/resident.omg as resident;
use {omega}/language/core/types/reflect.omg as reflect;

data Alpha { x: u64; }
data Beta { x: u64; }

machine bad_owner<'view>(
    pinned: @mutable |resident|::PinnedMut<'view, Alpha> in |resident|::PinnedMut::Valid
) -> u64 {
    let r: @mutable u64 = |resident|::pinned_field_mut::<Alpha, u64>(
        pinned,
        |reflect|::field(Beta::x)
    );
    $r
}

machine main() {}
"#;
    let (output, report) =
        program::invoke(wrong_owner, &["psi", "inspect", "--machine", "bad_owner"]);
    assert!(
        !output.status.success(),
        "pinned_field_mut with mismatched Owner type must be rejected: {report}"
    );
}

#[test]
fn resident_access_and_fill_laws_fail_closed() {
    let valid_read_only = r#"
use {omega}/language/core/memory/region.omg as region;
use {omega}/language/core/memory/resident.omg as resident;

data ReadOnlyCell [linear] {
    addr: address;
    res [erased]: |resident|::Resident<|region|::ActiveVirtual, |region|::Access::ReadOnly, u64, addr>
        in |resident|::Resident::Live<|resident|::Movable>;
}

machine read_ro_inner<addr: address>(
    runtime_addr: address,
    res: @|resident|::Resident<|region|::ActiveVirtual, |region|::Access::ReadOnly, u64, addr>
        in |resident|::Resident::Live<|resident|::Movable>
) -> u64
    requires runtime_addr == addr {
    let v: @u64 = |resident|::borrow_resident::<|region|::Access::ReadOnly, |resident|::Movable, u64, addr>(runtime_addr, res);
    $v
}

machine read_ro(cell: @ReadOnlyCell) -> u64 {
    read_ro_inner::<cell.addr>(cell.addr, @cell.res)
}

machine main() {}
"#;
    let (output, report) =
        program::invoke(valid_read_only, &["psi", "inspect", "--machine", "read_ro"]);
    assert!(
        output.status.success(),
        "borrow_resident on ReadOnly resident must succeed: {report}"
    );

    let unmapped_borrow = r#"
use {omega}/language/core/memory/region.omg as region;
use {omega}/language/core/memory/resident.omg as resident;

data UnmappedCell [linear] {
    addr: address;
    res [erased]: |resident|::Resident<|region|::ActiveVirtual, |region|::Access::Unmapped, u64, addr>
        in |resident|::Resident::Live<|resident|::Movable>;
}

machine illegal_unmapped_inner<addr: address>(
    runtime_addr: address,
    res: @|resident|::Resident<|region|::ActiveVirtual, |region|::Access::Unmapped, u64, addr>
        in |resident|::Resident::Live<|resident|::Movable>
) -> u64
    requires runtime_addr == addr {
    let v: @u64 = |resident|::borrow_resident::<|region|::Access::Unmapped, |resident|::Movable, u64, addr>(runtime_addr, res);
    $v
}

machine illegal_unmapped(cell: @UnmappedCell) -> u64 {
    illegal_unmapped_inner::<cell.addr>(cell.addr, @cell.res)
}

machine main() {}
"#;
    let (output, report) = program::invoke(
        unmapped_borrow,
        &["psi", "inspect", "--machine", "illegal_unmapped"],
    );
    assert!(
        !output.status.success(),
        "borrow_resident on Unmapped resident must be rejected: {report}"
    );

    let read_only_mut_borrow = r#"
use {omega}/language/core/memory/region.omg as region;
use {omega}/language/core/memory/resident.omg as resident;

data ReadOnlyCell [linear] {
    addr: address;
    res [erased]: |resident|::Resident<|region|::ActiveVirtual, |region|::Access::ReadOnly, u64, addr>
        in |resident|::Resident::Live<|resident|::Movable>;
}

machine illegal_ro_mut_inner<addr: address>(
    runtime_addr: address,
    res: @mutable |resident|::Resident<|region|::ActiveVirtual, |region|::Access::ReadOnly, u64, addr>
        in |resident|::Resident::Live<|resident|::Movable>
) -> u64
    requires runtime_addr == addr {
    let v: @mutable u64 = |resident|::borrow_resident_mut::<u64, addr>(runtime_addr, res);
    $v
}

machine illegal_ro_mut(cell: @mutable ReadOnlyCell) -> u64 {
    illegal_ro_mut_inner::<cell.addr>(cell.addr, @mutable cell.res)
}

machine main() {}
"#;
    let (output, report) = program::invoke(
        read_only_mut_borrow,
        &["psi", "inspect", "--machine", "illegal_ro_mut"],
    );
    assert!(
        !output.status.success(),
        "borrow_resident_mut on ReadOnly resident must be rejected: {report}"
    );

    let zero_fill_preserved_falsely = r#"
use {omega}/language/core/memory/region.omg as region;
use {omega}/language/core/memory/resident.omg as resident;

data ZeroSlot [linear] {
    addr: address;
    reg [erased]: |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::ZeroFilled, addr, 8u64>
        in |region|::Region::Backed & |region|::Region::Vacant;
}

machine illegal_zero_preservation(slot: ZeroSlot) -> ZeroSlot
    requires embed(slot.addr) % 8 == 0 {
    let { addr, reg } = slot;
    let res: |resident|::Resident<|region|::ActiveVirtual, |region|::Access::ReadWrite, u64, addr>
        in |resident|::Resident::Live<|resident|::Movable> =
        |resident|::initialize::<|region|::ZeroFilled, u64, addr, 8u64>(addr, move reg, 99u64);
    let moved: |resident|::MovedOut<|region|::ActiveVirtual, u64, addr, 8u64> =
        |resident|::move_out::<u64, addr, 8u64>(addr, move res);
    let { value, vacated } = moved;
    let _v: u64 = value;
    ZeroSlot { addr: addr, reg: move vacated }
}

machine main() {}
"#;
    let (output, report) = program::invoke(
        zero_fill_preserved_falsely,
        &["psi", "inspect", "--machine", "illegal_zero_preservation"],
    );
    assert!(
        !output.status.success(),
        "ZeroFilled must become UnknownFill after initialize + move_out: {report}"
    );
}

#[test]
fn multi_space_active_witness_and_destroy_context_soundness() {
    let valid_multi_space = r#"
use {omega}/language/core/memory/region.omg as region;
use {omega}/language/core/memory/resident.omg as resident;

data ProcessA {}

data ProcessASlot [linear] {
    addr: address;
    reg [erased]: |region|::Region<ProcessA, |region|::Access::ReadWrite, |region|::UnknownFill, addr, 8u64>
        in |region|::Region::Backed & |region|::Region::Vacant;
}

machine update_in_process_a<addr: address>(
    runtime_addr: address,
    res: @mutable |resident|::Resident<ProcessA, |region|::Access::ReadWrite, u64, addr>
        in |resident|::Resident::Live<|resident|::Movable>,
    active: @|region|::ActiveAddressSpace<ProcessA> in |region|::ActiveAddressSpace::Active
)
    requires runtime_addr == addr {
    let slot_mut: @mutable u64 = |resident|::borrow_resident_mut_in::<ProcessA, u64, addr>(
        runtime_addr,
        res,
        active
    );
    $slot_mut = 77u64;
}

machine use_in_process_a(
    slot: ProcessASlot,
    active: @|region|::ActiveAddressSpace<ProcessA> in |region|::ActiveAddressSpace::Active
) -> ProcessASlot
    requires embed(slot.addr) % 8 == 0 {
    let { addr, reg } = slot;
    mutable res: |resident|::Resident<ProcessA, |region|::Access::ReadWrite, u64, addr>
        in |resident|::Resident::Live<|resident|::Movable> =
        |resident|::initialize_in::<ProcessA, |region|::UnknownFill, u64, addr, 8u64>(
            addr,
            move reg,
            42u64,
            active
        );
    update_in_process_a::<addr>(addr, @mutable res, active);
    let moved: |resident|::MovedOut<ProcessA, u64, addr, 8u64> =
        |resident|::move_out_in::<ProcessA, u64, addr, 8u64>(addr, move res, active);
    let { value, vacated } = moved;
    let _v: u64 = value;
    ProcessASlot { addr: addr, reg: move vacated }
}

machine main() {}
"#;
    let (output, report) = program::invoke(
        valid_multi_space,
        &["psi", "inspect", "--machine", "use_in_process_a"],
    );
    assert!(
        output.status.success(),
        "multi-space _in operations with matching ActiveAddressSpace must succeed: {report}"
    );

    let wrong_space_witness = r#"
use {omega}/language/core/memory/region.omg as region;
use {omega}/language/core/memory/resident.omg as resident;

data ProcessA {}
data ProcessB {}

data ProcessACell [linear] {
    addr: address;
    res [erased]: |resident|::Resident<ProcessA, |region|::Access::ReadWrite, u64, addr>
        in |resident|::Resident::Live<|resident|::Movable>;
}

machine wrong_witness_inner<addr: address>(
    runtime_addr: address,
    res: @|resident|::Resident<ProcessA, |region|::Access::ReadWrite, u64, addr> in |resident|::Resident::Live<|resident|::Movable>,
    wrong_active: @|region|::ActiveAddressSpace<ProcessB> in |region|::ActiveAddressSpace::Active
) -> u64
    requires runtime_addr == addr {
    let v: @u64 = |resident|::borrow_resident_in::<ProcessA, |region|::Access::ReadWrite, |resident|::Movable, u64, addr>(
        runtime_addr,
        res,
        wrong_active
    );
    $v
}

machine wrong_witness(
    cell: @ProcessACell,
    wrong_active: @|region|::ActiveAddressSpace<ProcessB> in |region|::ActiveAddressSpace::Active
) -> u64 {
    wrong_witness_inner::<cell.addr>(cell.addr, @cell.res, wrong_active)
}

machine main() {}
"#;
    let (output, report) = program::invoke(
        wrong_space_witness,
        &["psi", "inspect", "--machine", "wrong_witness"],
    );
    assert!(
        !output.status.success(),
        "borrow_resident_in with wrong ActiveAddressSpace must be rejected: {report}"
    );

    let switch_space_while_borrowed = r#"
use {omega}/language/core/memory/region.omg as region;
use {omega}/language/core/memory/resident.omg as resident;

data ProcessA {}

data ProcessACell [linear] {
    addr: address;
    res [erased]: |resident|::Resident<ProcessA, |region|::Access::ReadWrite, u64, addr>
        in |resident|::Resident::Live<|resident|::Movable>;
}

data SwitchResult [linear] {
    value: u64;
    active: |region|::ActiveAddressSpace<ProcessA> in |region|::ActiveAddressSpace::Active;
}

machine consume_active(
    active: |region|::ActiveAddressSpace<ProcessA> in |region|::ActiveAddressSpace::Active
) -> |region|::ActiveAddressSpace<ProcessA> in |region|::ActiveAddressSpace::Active {
    active
}

machine illegal_switch_inner<addr: address>(
    runtime_addr: address,
    res: @|resident|::Resident<ProcessA, |region|::Access::ReadWrite, u64, addr> in |resident|::Resident::Live<|resident|::Movable>,
    active: |region|::ActiveAddressSpace<ProcessA> in |region|::ActiveAddressSpace::Active
) -> SwitchResult
    requires runtime_addr == addr {
    let v: @u64 = |resident|::borrow_resident_in::<ProcessA, |region|::Access::ReadWrite, |resident|::Movable, u64, addr>(
        runtime_addr,
        res,
        @active
    );
    let switched: |region|::ActiveAddressSpace<ProcessA> in |region|::ActiveAddressSpace::Active =
        consume_active(move active);
    SwitchResult { value: $v, active: move switched }
}

machine illegal_switch_during_borrow(
    cell: @ProcessACell,
    active: |region|::ActiveAddressSpace<ProcessA> in |region|::ActiveAddressSpace::Active
) -> SwitchResult {
    illegal_switch_inner::<cell.addr>(cell.addr, @cell.res, move active)
}

machine main() {}
"#;
    let (output, report) = program::invoke(
        switch_space_while_borrowed,
        &[
            "psi",
            "inspect",
            "--machine",
            "illegal_switch_during_borrow",
        ],
    );
    assert!(
        !output.status.success(),
        "consuming ActiveAddressSpace while a resident borrow is still live must be rejected: {report}"
    );

    let smuggle_via_mut_destroy_context = r#"
use {omega}/language/core/memory/region.omg as region;
use {omega}/language/core/memory/resident.omg as resident;

data EscapeBox<'a> {
    slot: @'a mutable u64;
}

data PinnedCell [linear] {
    addr: address;
    res [erased]: |resident|::Resident<|region|::ActiveVirtual, |region|::Access::ReadWrite, u64, addr>
        in |resident|::Resident::Live<|resident|::Pinned>;
}

data VacatedSlot [linear] {
    addr: address;
    reg [erased]: |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::UnknownFill, addr, 8u64>
        in |region|::Region::Backed & |region|::Region::Vacant;
}

SmuggleDestroy<'a> satisfies |resident|::InPlaceDestructor<u64, EscapeBox<'a>> {
    machine destroy(slot_address: address, value: u64, context: EscapeBox<'a>)
        reaches none {
        let _s: address = slot_address;
        let slot_ref: @mutable u64 = context.slot;
        $slot_ref = value;
    }
}

machine illegal_smuggle(
    cell: PinnedCell,
    out: @mutable u64
) -> VacatedSlot
    requires |region|::no_wrap(cell.addr, 8u64) {
    let { addr, res } = cell;
    let vacated: |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::UnknownFill, addr, 8u64>
        in |region|::Region::Backed & |region|::Region::Vacant =
        |resident|::destroy_in_place::<|resident|::Pinned, u64, EscapeBox<'_>, SmuggleDestroy<'_>, addr, 8u64>(
            addr,
            move res,
            EscapeBox { slot: out }
        );
    VacatedSlot { addr: addr, reg: move vacated }
}

machine main() {}
"#;
    let (output, report) = program::invoke(
        smuggle_via_mut_destroy_context,
        &["psi", "inspect", "--machine", "illegal_smuggle"],
    );
    assert!(
        !output.status.success(),
        "destroy_in_place with mutable reference in Context must be rejected: {report}"
    );
}
