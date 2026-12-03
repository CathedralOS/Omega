"""Exercise shared child loans of mutable record and array parameters on Alpha."""
from compiler_cases import run_cases


def record(body, helpers=""):
    return """data Arena { handle:u16; }
        machine see(arena:@Arena)->u16 { arena.handle }
        machine set(arena:@mutable Arena)->u16 { arena.handle=42; arena.handle }
        """ + helpers + """
        machine run(arena:@mutable Arena)->u16 { """ + body + """ }
        machine main()->u8 { let mutable arena:Arena; arena.handle=41;
            match run(@mutable arena)==42u16 { true -> 42, _ -> 7 } }
    """


PROGRAMS = (
    ("resume-owning-loan", record("let old:u16=see(arena); arena.handle=42; "
                                  "match old==41 {true->arena.handle,_->0}"), 42),
    ("nested-shared-transfer", record(
        "arena.handle=42; transition { _ -> read(arena) } "
        "machine read(held:@Arena)->u16 { see(held) }"), 42),
    ("shared-siblings", record("arena.handle=42; both(arena,arena)",
        "machine both(left:@Arena,right:@Arena)->u16 "
        "{ match left.handle==right.handle {true->left.handle,_->0} }"), 42),
    ("array-view", """machine read(items:@[u16;3])->u16 { items[1] }
        machine run(items:@mutable [u16;3])->u16 {
            let old:u16=read(items); items[1]=42;
            match old==513u16 {true->read(items),_->0}
        }
        machine main()->u8 { let mutable handles:[u16;3]=[9,513,8];
            match run(@mutable handles)==42 {true->42,_->7} }""", 42),
)
REFUSALS = (
    ("shared-cannot-upgrade", record("read(arena)",
        "machine read(held:@Arena)->u16 { set(held) }"), 2),
    ("different-referent", record("other(arena)",
        "data Other {handle:u16;} machine other(held:@Other)->u16 {held.handle}"), 2),
    ("conflicting-child-loans", record("pair(arena,arena)",
        "machine pair(left:@Arena,right:@mutable Arena)->u16 {right.handle=42;left.handle}"), 1),
    ("write-during-arguments", record("pair(arena,set(arena))",
        "machine pair(left:@Arena,value:u16)->u16 {left.handle}"), 1),
    ("write-through-shared", record("bad(arena)",
        "machine bad(held:@Arena)->u16 {held.handle=42;held.handle}"), 1),
    ("different-array-extent", """machine read(items:@[u16;2])->u16 {items[1]}
        machine bad(items:@mutable [u16;3])->u16 {read(items)}
        machine main()->u8 {42}""", 2),
    ("different-array-element", """machine read(items:@[u8;3])->u8 {items[1]}
        machine bad(items:@mutable [u16;3])->u8 {read(items)}
        machine main()->u8 {42}""", 2),
)


if __name__ == "__main__":
    run_cases(__doc__, PROGRAMS, REFUSALS)
