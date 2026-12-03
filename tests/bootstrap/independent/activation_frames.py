"""Run suspended calls, aggregate argument copies and frame-relative loans on Alpha."""
from compiler_cases import run_cases


OWNED_RECORD = """data Cell [copy] { value:u8; }
    machine run(outer:bool)->u8 terminates? {
        let mutable cell:Cell;
        cell.value = match outer { true -> 42, _ -> 7 };
        let child:u8 = match outer { true -> run(false), _ -> 0 };
        cell.value
    }
    machine main()->u8 { run(true) }"""

ARGUMENTS = """data Pair [copy] { first:u16; last:u16; }
    machine pair(value:u16)->Pair { Pair {first:1, last:value} }
    machine observe(left:Pair, right:Pair)->u8 {
        match left.last==513u16 && right.last==7u16 { true -> 42, _ -> 7 }
    }
    machine main()->u8 terminates? { observe(pair(513), pair(7)) }"""

LOCAL_LOAN = """machine outer()->u8 {
        let mutable tmp:[u16;3];
        tmp[1]=513u16;
        read(@mutable tmp)
        machine read(items:@mutable [u16;3])->u8 {
            match items[1]==513 { true -> 42, _ -> 7 }
        }
    }
    machine main()->u8 { outer() }"""

PROGRAMS = (
    ("recursive-owned-record", OWNED_RECORD, 42),
    ("aggregate-arguments", ARGUMENTS, 42),
    ("ordinary-local-loan", LOCAL_LOAN, 42),
    ("recursive-array", """machine run(outer:bool)->u8 terminates? {
        let mutable values:[u16;3];
        values[2] = match outer { true -> 513u16, _ -> 7u16 };
        let child:u8 = match outer { true -> run(false), _ -> 0 };
        match values[2]==513u16 { true -> 42, _ -> 7 }
    } machine main()->u8 {run(true)}""", 42),
    ("recursive-write-through-loan", """data Cell {value:u8;}
        machine run(cell:@mutable Cell, outer:bool)->u8 terminates? {
            let next:u8 = match outer {true -> run(cell,false), _ -> set(cell)};
            cell.value
        }
        machine set(cell:@mutable Cell)->u8 {cell.value=42; cell.value}
        machine main()->u8 {let mutable cell:Cell; cell.value=7; run(@mutable cell,true)}""", 42),
    ("tail-forwards-parent-loan", """data Cell { value:u8; }
        machine run(cell:@mutable Cell)->u8 terminates? {
            transition { _ -> next(cell) }
            machine next(held:@mutable Cell)->u8 { held.value=42; held.value }
        }
        machine main()->u8 {let mutable cell:Cell; let done:u8=run(@mutable cell); cell.value}""", 42),
    ("cross-owner-tail-restores-caller", """data Cell { value:u8; }
        machine last(value:u8)->u8 {value}
        machine first(value:u8)->u8 { transition { _ -> last(value) } }
        machine main()->u8 terminates? {
            let mutable cell:Cell; cell.value=42;
            let seen:u8=first(7);
            match seen==7 {true->cell.value, _->0}
        }""", 42),
    ("cross-owner-tail-arguments", """data Pair [copy] {first:u16;last:u16;}
        machine last(left:Pair,right:Pair)->u8 {
            match left.last==513u16 && right.last==7u16 {true->42,_->7}
        }
        machine route(right:Pair,left:Pair)->u8 {transition {_ -> last(left,right)}}
        machine main()->u8 terminates? {
            route(Pair {first:0,last:7},Pair {first:0,last:513})
        }""", 42),
    ("recursive-import", (
        "use part1.omg; machine main()->u8 { |part1|::run(true) }",
        OWNED_RECORD[:OWNED_RECORD.index("machine main")].replace("machine run", "public machine run"),
    ), 42),
    ("owned-local-tail-transfer", """data Cell {value:u8;}
        machine main()->u8 {
            let mutable cell:Cell; cell.value=42;
            transition { _ -> read(@mutable cell) }
            machine read(held:@mutable Cell)->u8 { held.value }
        }""", 42),
)
REFUSALS = (
    ("conflicting-call-loans", """data Cell {value:u8;}
        machine main()->u8 {let mutable cell:Cell; check(@cell,@mutable cell)
            machine check(left:@Cell,right:@mutable Cell)->u8 {right.value=7; left.value}
        }""", 1),
)


if __name__ == "__main__":
    run_cases(__doc__, PROGRAMS, REFUSALS)
