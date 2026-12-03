"""Compile and run the product kernel’s term arena and constructors on Alpha."""
from compiler_cases import ROOT, encode, run_cases


def kernel_request(entry, stop_before, required):
    kernel = ROOT / "source/subsystems/compiler/math-kernel"
    term, boundary, _ = (kernel / "term.omg").read_bytes().partition(stop_before)
    if not boundary or required not in term:
        raise ValueError("could not locate the complete production term declarations")
    units = [(0, entry), (1, term), (1, (kernel / "levels.omg").read_bytes())]
    packet, _, _, _ = encode(
        [("app", 0), ("kernel", 1)], [(0, 1, "kernel")], units, 0, b"main",
        paths=["main.omg", "term.omg", "levels.omg"],
    )
    return packet


def arena_reset_request():
    entry = b"""use {kernel}/term.omg;
machine main() -> u8 terminates? {
    let mutable arena: |term|::TermArena;
    |term|::term_arena_reset(@mutable arena);
    let initialized: bool = arena.count == 17 && arena.tag[16] == |term|::T_VAR
        && arena.req_bind[16] == 16;
    arena.hc_slots[37] = 9;
    arena.hc_dirty[0] = 37;
    arena.hc_dirty_len = 1;
    arena.dirty = true;
    |term|::term_arena_reset(@mutable arena);
    match initialized && arena.hc_slots[37] == 0 && arena.hc_dirty_len == 0 && !arena.dirty {
        true -> 42, _ -> 7
    }
}
"""
    return kernel_request(entry, b"public machine term_is_valid(", b"public machine term_arena_reset(")


def term_insertion_request():
    entry = b"""use {kernel}/term.omg;
machine main()->u8 terminates? {
    let mutable arena: |term|::TermArena;
    |term|::term_arena_reset(@mutable arena);
    let first:u32=|term|::term_insert_node(@mutable arena,5,23,0,0,0,0,0);
    let same:u32=|term|::term_insert_node(@mutable arena,5,23,0,0,0,0,0);
    let collision:u32=|term|::term_insert_node(@mutable arena,5,16407,0,0,0,0,0);
    arena.const_levels[0]=3; arena.const_levels[1]=9;
    arena.const_levels[2]=3; arena.const_levels[3]=9;
    arena.const_levels_len=4;
    let constant:u32=|term|::term_insert_node(@mutable arena,25,91,0,2,0,0,0);
    let same_constant:u32=|term|::term_insert_node(@mutable arena,25,91,2,2,0,0,0);
    match first==17 && first==same && collision==18 && constant==19 &&
        same_constant==constant && arena.count==20 && arena.hc_dirty_len==3 {
        true->42,_->7
    }
}"""
    return kernel_request(entry, b"public machine term_mk(", b"public machine term_insert_node(")


def term_construction_request():
    entry = b"""use {kernel}/term.omg; use {kernel}/levels.omg;
machine main()->u8 terminates? {
    let mutable arena: |term|::TermArena;
    let mutable level_arena: |levels|::LevelArena;
    |term|::term_arena_reset(@mutable arena);
    |levels|::level_arena_reset(@mutable level_arena);
    let p:u16 = |levels|::level_param(@mutable level_arena, 1);
    let arguments:[u16;2]=[0,p];
    let handle:u32 = |term|::term_const(@level_arena, @mutable arena, 9, @arguments[0..2]);
    let saved:u32 = arena.count;
    let okay:bool = handle != 0 && arena.const_levels_len == 2 && arena.const_levels[1] == p;
    arena.const_levels_len = 4095;
    let overflow:u32 = |term|::term_const(@level_arena, @mutable arena, 10, @arguments[0..2]);
    match okay && overflow == 0 && arena.count == saved && arena.const_levels_len == 4095 {true->42,_->7}
}"""
    return kernel_request(entry, b"public machine term_structurally_equal(", b"public machine term_const(")


if __name__ == "__main__":
    run_cases(__doc__, (
        ("term-arena-reset", arena_reset_request(), 42),
        ("term-insertion", term_insertion_request(), 42),
        ("term-construction", term_construction_request(), 42),
    ), ())
