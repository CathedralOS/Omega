"""Run the math kernel's level constructors and check exact u32/u64 literal sums on Alpha."""
from compiler_cases import ROOT, run_cases


def kernel_constructors():
    source = (ROOT / "source/subsystems/compiler/math-kernel/levels.omg").read_text()
    return source[:source.index("public machine level_succ(")] + """
        machine main()->u8 {
            let mutable arena:LevelArena;
            let first:u16=level_const(@mutable arena,3);
            let second:u16=level_param(@mutable arena,3);
            let cached_const:u16=level_const(@mutable arena,3);
            let cached_param:u16=level_param(@mutable arena,3);
            let cached:bool=first==cached_const && second==cached_param && first!=second
                && arena.count==2u16 && arena.dirty;
            level_arena_reset(@mutable arena);
            match cached && arena.count==0u16 && !arena.dirty && arena.param_has[3]==0
                && arena.const_has[3]==0 {true->42,_->7}
        }"""


def bounded_sum(width):
    return f"""machine add(value:u{width})->u{width} requires value<=2147483647 {{value+2147483647}}
        machine main()->u8 {{match add(2147483647)==4294967294u{width} {{true->42,_->7}}}}"""


PROGRAMS = (
    ("production-constructors", kernel_constructors(), 42),
    ("bounded-word", bounded_sum(32), 42),
    ("bounded-wide", bounded_sum(64), 42),
    ("zero-addend", """machine same(value:u32)->u32 {value+0}
        machine main()->u8 {match same(4294967295)==4294967295u32 {true->42,_->7}}""", 42),
)
REFUSALS = (
    ("right-bound-does-not-bound-left", """machine add(value:u32, index:u32)->u32
        requires index<8 {value+1} machine main()->u8 {42}""", 2),
    ("unknown-operand", "machine add(value:u32)->u32 {value+1} machine main()->u8 {42}", 2),
    ("invalidated-field", """data Cell {value:u32;}
        machine change(c:@mutable Cell) {c.value=4294967295;}
        machine add(c:@mutable Cell)->u32 requires c.value<8 {change(c); c.value+1}
        machine main()->u8 {42}""", 2),
)


if __name__ == "__main__":
    run_cases(__doc__, PROGRAMS, REFUSALS)
