"""Compile unsigned entry ceilings and run the level successor on Alpha."""
from compiler_cases import ROOT, run_cases


def successor(width, addend):
    maximum = (1 << width) - 1
    last = maximum - addend
    return f"""const LIMIT:u{width}={last + 1};
        machine run(v:u{width})->u{width} {{
            transition v<LIMIT {{true->bump(v), _->0}}
            machine bump(v:u{width})->u{width} requires v<LIMIT {{v+{addend}}}
        }}
        machine main()->u8 {{match run({last})=={maximum}u{width} &&
            run(LIMIT)==0u{width} {{true->42, _->7}}}}"""


def kernel_successor():
    source = (ROOT / "source/subsystems/compiler/math-kernel/levels.omg").read_text()
    return source[:source.index("public machine level_max(")] + """
        machine main()->u8 {
            let mutable arena:LevelArena;
            let first:u16=level_const(@mutable arena,4294967294);
            let folded:LevelRes=level_succ(@mutable arena,first);
            let overflow:LevelRes=level_succ(@mutable arena,folded.handle);
            match folded.err==ERR_OK && overflow.err==ERR_LEVEL_OVERFLOW &&
                arena.count==2u16 {true->42,_->7}
        }"""


PROGRAMS = (
    ("production-level-successor", kernel_successor(), 42),
    ("last-word", successor(32, 1), 42),
    ("two-below-limit", successor(32, 2), 42),
    ("last-wide", successor(64, 1), 42),
    ("wide-two-below", successor(64, 2), 42),
    ("add-high-limb", successor(64, 4294967296), 42),
    ("strict-limb-borrow", """machine call(v:u64)->u64 requires v<4294967296 {v}
        machine main()->u8 {match call(4294967295)==4294967295u64 {true->42,_->7}}""", 42),
    ("strict-sign-bit", """machine call(v:u64)->u64 requires v<2147483648 {v}
        machine main()->u8 {match call(2147483647)==2147483647u64 {true->42,_->7}}""", 42),
)
REFUSALS = (
    ("inclusive-maximum", """machine bump(v:u32)->u32 requires v<=4294967295 {v+1}
        machine main()->u8 {42}""", 2),
    ("different-variable", """machine bump(a:u64,b:u64)->u64 requires a<18446744073709551615 {b+1}
        machine main()->u8 {42}""", 2),
    ("larger-addend", """machine bump(v:u32)->u32 requires v<4294967295 {v+2}
        machine main()->u8 {42}""", 2),
    ("weaker-guard", """machine run(v:u32)->u32 {
        transition v<=4294967295 {true->bump(v),_->0}
        machine bump(v:u32)->u32 requires v<4294967295 {v+1}}
        machine main()->u8 {42}""", 2),
    ("same-low-different-high", """machine read(v:u64)->u64 requires v<4294967296 {v}
        machine main()->u8 {let unused:u64=read(8589934591);42}""", 2),
    ("stale-field", """data Counter {value:u64;}
        machine change(c:@mutable Counter) {c.value=18446744073709551615;}
        machine bump(c:@mutable Counter)->u64 requires c.value<18446744073709551615 {
            change(c);c.value+1}
        machine main()->u8 {42}""", 2),
)


if __name__ == "__main__":
    run_cases(__doc__, PROGRAMS, REFUSALS)
