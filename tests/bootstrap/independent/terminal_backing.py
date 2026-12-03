"""Check the lifetime and aliasing of caller storage across terminal transfers."""
from compiler_cases import run_cases


CELL = "data Cell [copy] {value:u8;} "

# The target's parameter and scratch homes differ from the caller's. Returning
# an aggregate also exercises cleanup of the saved frame before the outer read.
PROGRAMS = (
    ("cross-machine", CELL + """machine first()->Cell terminates? {
        let mutable local:Cell; local.value=39;
        transition {_ -> update(@mutable local,3)}
    }
    machine update(held:@mutable Cell, extra:u8)->Cell terminates? {
        let scratch:Cell=Cell {value:extra};
        held.value=match scratch.value==3 && held.value==39 {true->42,_->7}; $held
    }
    machine main()->u8 terminates? {let result:Cell=first(); result.value}""", 42),
    ("cross-file", (
        "use part1.omg; machine main()->u8 terminates? {let mutable x:|part1|::Cell;"
        "x.value=42; transition {_ -> |part1|::read(@x,7)} }",
        "public " + CELL + "public machine read(x:@Cell,scratch:u8)->u8 {x.value}"), 42),
    ("forward-through-cycle", CELL + """machine main()->u8 terminates? {
        let mutable local:Cell; local.value=42; transition {_ -> loop_read(@local,true)}
        machine loop_read(x:@Cell,again:bool)->u8 terminates? {
            transition again {true->loop_read(x,false),_->x.value}
        }
    }""", 42),
    ("consumed-before-reentry", CELL + """machine run(round:u8,prior:u8)->u8 terminates? {
        let mutable current:Cell;
        current.value=match round==0 {true->13,_->29};
        transition {_->consume(@current,round,prior)}
        machine consume(held:@Cell,round:u8,prior:u8)->u8 terminates? {
            transition round==0 {true->run(1,held.value),_->match prior==13 && held.value==29 {true->42,_->7}}
        }
    }
    machine main()->u8 terminates? {run(0,0)}""", 42),
    ("forwards-a-different-input", """machine run(buffer:@mutable [u8;2],round:u8)->u8 terminates? {
        let mutable local:[u8;2]; local[0]=round;
        transition {_->consume(@local,buffer,round)}
        machine consume(held:@[u8;2],buffer:@mutable [u8;2],round:u8)->u8 terminates? {
            buffer[0]=held[0];
            transition round==7 {true->run(buffer,42),_->buffer[0]}
        }
    }
    machine main()->u8 terminates? {let mutable buffer:[u8;2];run(@mutable buffer,7)}""", 42),
)
REFUSALS = (
    ("reenters-lending-state", CELL + """machine run(x:@Cell,again:bool)->u8 terminates? {
        let mutable local:Cell; local.value=7;
        transition again {true->run(@local,false),_->x.value}
    }
    machine main()->u8 terminates? {let local:Cell; run(@local,true)}""", 2),
    ("cycle-forwards-loan", CELL + """machine run(old:@Cell,again:bool)->u8 terminates? {
        let local:Cell;
        transition again {true->next(@local),_->old.value}
        machine next(held:@Cell)->u8 terminates? {transition {_ -> run(held,false)}}
    }
    machine main()->u8 terminates? {let initial:Cell;run(@initial,true)}""", 2),
    ("second-loan-survives", CELL + """machine run(old:@Cell,again:bool)->u8 terminates? {
        let local:Cell;
        transition again {true->next(@local,@local),_->old.value}
        machine next(first:@Cell,second:@Cell)->u8 terminates? {transition {_ -> run(second,false)}}
    }
    machine main()->u8 terminates? {let initial:Cell;run(@initial,true)}""", 2),
    ("projected-loan-survives", CELL + """data Pair [copy] {field:Cell;}
    machine run(prev:@Cell,again:bool)->u8 terminates? {
        let local:Pair;transition again {true->handoff(@local),_->prev.value}
        machine handoff(held:@Pair)->u8 terminates? {transition {_->run(@held.field,false)}}
    }
    machine main()->u8 terminates? {let initial:Cell;run(@initial,true)}""", 2),
    ("mutable-borrow-of-immutable-local", CELL + """machine main()->u8 {
        let local:Cell; transition {_ -> update(@mutable local)}
        machine update(held:@mutable Cell)->u8 {held.value=7; held.value}
    }""", 1),
    ("alias-in-one-transfer", CELL + """machine main()->u8 {
        let mutable local:Cell; transition {_ -> use_both(@local,@mutable local)}
        machine use_both(read:@Cell,write:@mutable Cell)->u8 {write.value=7; read.value}
    }""", 1),
)


if __name__ == "__main__":
    run_cases(__doc__, PROGRAMS, REFUSALS)
