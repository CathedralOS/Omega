"""Check reentrant calls and terminal transfers against the exact program invocation graph."""
from compiler_cases import run_cases


# Unused bodies still owe their published guarantees. An infinite body in a
# negative case is never selected for execution.
PARTIAL = "machine unused()->u8 terminates? {0} "
SELF = "machine loop()->u8 {loop()} "
MAIN = "machine main()->u8 {42}"
RELAY = """machine leaf(v:u8)->u8 {v}
    machine relay(v:u8)->u8 {transition {_->leaf(v)}}
    machine main()->u8 {relay(42)}"""
MUTUAL = """machine first(done:bool)->u8 terminates? {
        match done {true->42,_->second(true)}
    }
    machine second(done:bool)->u8 terminates? {transition {_->first(done)}}
    machine main()->u8 {first(false)}"""


PROGRAMS = (
    ("acyclic-global-transfer", RELAY, 42),
    ("acyclic-with-unrelated-optout", PARTIAL + RELAY, 42),
    ("cross-owner-borrow", """data Cell {v:u8;}
        machine leaf(cell:@mutable Cell)->u8 {cell.v=42;cell.v}
        machine relay(cell:@mutable Cell)->u8 {transition {_->leaf(cell)}}
        machine main()->u8 {let mutable cell:Cell; let value:u8=relay(@mutable cell);cell.v}""", 42),
    ("marked-mutual-component", MUTUAL, 42),
    ("nested-marked-component", """machine outer()->u8 {work(false)
        machine work(done:bool)->u8 terminates? {match done {true->42,_->work(true)}}}
        machine main()->u8 {outer()}""", 42),
    ("component-in-import", (
        "use part1.omg; machine main()->u8 {|part1|::run(false)}",
        """public machine run(done:bool)->u8 terminates? {match done {true->42,_->run(true)}}""",
    ), 42),
    ("disconnected-alternatives", """machine main()->u8 {left()
        machine left()->u8 {7} machine right()->u8 {left()}}""", 7),
    ("acyclic-transfer-retains-local", """data Cell {value:u8;}
        machine read(cell:@Cell)->u8 {cell.value}
        machine main()->u8 {let mutable cell:Cell; cell.value=42; transition {_->read(@cell)}}""", 42),
)
REFUSALS = (
    ("uninhabited-result-cycle", """data Void requires false {}
        machine forever()->Void {forever();} """ + MAIN, 2),
    ("unrelated-optout", PARTIAL + SELF + MAIN, 2),
    ("nested-sibling-optout", """machine outer()->u8 {42
        machine unused()->u8 terminates? {0} machine loop()->u8 {loop()}}""" + MAIN, 2),
    ("foreign-unit-optout", (
        "use part1.omg; " + SELF + MAIN,
        "public machine unrelated()->u8 terminates? {1}",
    ), 2),
    ("partial-member-does-not-cover-peer", MUTUAL.replace("first(done:bool)->u8 terminates?", "first(done:bool)->u8"), 2),
    ("reentry-through-global-transfer", """machine first()->u8 {second()}
        machine second()->u8 {transition {_->first()}}""" + MAIN, 2),
    ("global-tail-cycle-without-progress", """machine first()->u8 {transition {_->second()}}
        machine second()->u8 {transition {_->first()}}""" + MAIN, 2),
)


if __name__ == "__main__":
    run_cases(__doc__, PROGRAMS, REFUSALS)
