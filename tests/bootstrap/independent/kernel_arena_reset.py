"""Compile and run the product term arena's initialization and sparse reset on Alpha."""
from compiler_cases import ROOT, encode, run_cases


def arena_reset_request():
    kernel = ROOT / "source/subsystems/compiler/math-kernel"
    # The rest of term.omg includes constructors beyond this bootstrap profile.
    # Keep every original declaration through the entire reset operation.
    term, next_declaration, _ = (kernel / "term.omg").read_bytes().partition(
        b"public machine term_is_valid("
    )
    if not next_declaration or b"public machine term_arena_reset(" not in term:
        raise ValueError("could not locate the complete term arena reset")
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
    units = [(0, entry), (1, term), (1, (kernel / "levels.omg").read_bytes())]
    packet, _, _, _ = encode(
        [("app", 0), ("kernel", 1)], [(0, 1, "kernel")], units, 0, b"main",
        paths=["main.omg", "term.omg", "levels.omg"],
    )
    return packet


if __name__ == "__main__":
    run_cases(__doc__, (("term-arena-reset", arena_reset_request(), 42),), ())
