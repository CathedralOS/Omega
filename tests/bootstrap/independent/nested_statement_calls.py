"""Run ordinary call statements and explicit result discards through the bootstrap compiler."""
from compiler_cases import ROOT, run_cases


def kernel_reset():
    source = (ROOT / "source/subsystems/compiler/math-kernel/levels.omg").read_text()
    return source[:source.index("public machine level_const(")] + """
        machine main()->u8 {
            let mutable arena:LevelArena;
            arena.dirty=true; arena.count=13;
            arena.const_has[0]=1; arena.param_has[7]=1; arena.val[12]=513;
            level_arena_reset(@mutable arena);
            match !arena.dirty && arena.count==0u16 && arena.const_has[0]==0
                && arena.param_has[7]==0 && arena.val[12]==513u32 {true->42,_->7}
        }"""


PROGRAMS = (
    ("production-arena-reset", kernel_reset(), 42),
    ("nested-unit-continuation", """data Cell {value:u8;}
        machine main()->u8 {let mutable c:Cell;
            write(@mutable c); c.value
            machine write(c:@mutable Cell) {c.value=42;}
        }""", 42),
    ("discarded-helper-still-runs", """data Cell {value:u8;}
        machine main()->u8 {let mutable c:Cell; _ = write(@mutable c); c.value
            machine write(c:@mutable Cell)->u16 {c.value=42; 513u16}
        }""", 42),
    ("discarded-import-still-runs", (
        "use part1.omg; machine main()->u8 {let mutable c:|part1|::Cell; "
        "_ = |part1|::write(@mutable c); c.value}",
        "public data Cell {value:u8;} public machine write(c:@mutable Cell)->u16 {c.value=42;513}",
    ), 42),
    ("discard-preserves-unrelated-entry", """machine observe()->u8 {7}
        machine use_bound(i:u64)->u8 requires i<2 {_ = observe(); read(i)
            machine read(i:u64)->u8 requires i<2 {42}}
        machine main()->u8 {use_bound(1)}""", 42),
    ("nested-private-entry", """machine main()->u8 {
        consume(1); 42
        machine consume(index:u64) requires index<2 { }
    }""", 42),
)
REFUSALS = (
    ("implicit-global-discard", "machine value()->u8 {7} machine main()->u8 {value();42}", 1),
    ("implicit-nested-discard", "machine main()->u8 {value();42 machine value()->u8 {7}}", 1),
    ("discarded-call-still-invalidates-entry", """data Cell {index:u64;}
        machine write(c:@mutable Cell)->u8 {c.index=8;7}
        machine use_bound(c:@mutable Cell)->u8 requires c.index<2 {
            _ = write(c); read(c.index)
            machine read(i:u64)->u8 requires i<2 {42}}
        machine main()->u8 {42}""", 2),
    ("wrong-arity", "machine main()->u8 {work();42 machine work(v:u8) {}}", 1),
    ("unproved-private-entry", "machine main()->u8 {work(2);42 machine work(v:u64) requires v<2 {}}", 2),
    ("unproved-discarded-call", "machine main()->u8 {_ = value(2);42 machine value(v:u64)->u8 requires v<2 {7}}", 2),
    ("conflicting-loans", """data Cell {value:u8;}
        machine main()->u8 {let mutable c:Cell; work(@mutable c,@c);42
            machine work(left:@mutable Cell,right:@Cell){left.value=right.value;}
        }""", 1),
    ("suspended-cycle", "machine main()->u8 {work();42 machine work(){work();}}", 2),
    ("statement-reach", """boundary trait Device {} machine main()->u8 reaches none {
        work();42 machine work() reaches Device {}}""", 1),
    ("discard-reach", """boundary trait Device {} machine main()->u8 reaches none {
        _ = work();42 machine work()->u8 reaches Device {7}}""", 1),
    ("unacknowledged-blocking", "machine main()->u8 {work();42 machine work() blocks {}}", 1),
)


if __name__ == "__main__":
    run_cases(__doc__, PROGRAMS, REFUSALS)
