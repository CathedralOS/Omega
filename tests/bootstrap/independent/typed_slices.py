"""Check typed shared slice elements, lengths and reborrows on the audited Alpha seed."""
from compiler_cases import ROOT, fixture_cases, run_cases


def kernel_lookup():
    source = (ROOT / "tests/fixtures/bootstrap/kernel_terms/kernel/levels.omg").read_text()
    constants = [line for line in source.splitlines() if line.startswith((
        "public const ERR_OK:", "public const ERR_UNBOUND_LEVEL_PARAM:"))]
    start = source.index("public data LevelRes")
    result = source[start:source.index("}", start) + 1]
    start = source.index("    machine lookup_param(")
    states = source[start:source.index("    machine run_worklist(", start)]
    return "\n".join(constants) + "\n" + result + """
        machine lookup(index:u32,args:@[u16])->LevelRes terminates? {
            transition { _ -> lookup_param(index,args) }
        """ + states + """}
        machine main()->u8 {
            mutable args:[u16;3]; args[1]=513;
            let found:LevelRes=lookup(1,@args[..]);
            let absent:LevelRes=lookup(3,@args[..]);
            match found.handle==513u16 && found.err==ERR_OK && absent.err==ERR_UNBOUND_LEVEL_PARAM {
                true->42, _->7
            }
        }"""


widened_sub_guard = """
machine pop(buf: @mutable [u32], idx: u32) -> u8 requires (idx as u64) < buf.length {
    match buf[idx as u64] == 42 { true -> 42, _ -> 7 }
}
machine step(buf: @mutable [u32], sp: u32) -> u8 {
    transition sp > 0 && ((sp - 1) as u64) < buf.length {
        true -> pop(buf, sp - 1),
        _ -> 0
    }
}
machine main() -> u8 {
    mutable buf: [u32; 4];
    buf[1] = 42;
    step(@mutable buf[..], 2)
}
"""

if __name__ == "__main__":
    programs, refusals = fixture_cases(ROOT / "tests/fixtures/bootstrap/compiler_cases/typed_slices")
    lookup = kernel_lookup()
    programs.append(("kernel-parameter-lookup", lookup, 42))
    programs.append(("widened-sub-slice-guard", widened_sub_guard, 42))
    refusals.append(("guard-on-different-index", lookup.replace("ret_arg(args, pu)", "ret_arg(args, 99)"), 2))
    refusals.append(("widened-sub-slice-guard-mismatch",
                     widened_sub_guard.replace("((sp - 1) as u64) < buf.length", "((sp - 2) as u64) < buf.length")
                     .replace("sp > 0", "sp > 1"), 2))
    refusals.append(("widened-sub-slice-guard-weak",
                     widened_sub_guard.replace("((sp - 1) as u64) < buf.length", "((sp - 1) as u64) <= buf.length"), 2))
    run_cases(__doc__, programs, refusals)
