"""Check braced Omega transitions through construction and native Alpha execution."""
from compiler_cases import run_cases


def pick(arms, flag):
    return f"""machine pick(flag:bool)->u8 {{transition flag {{{arms}}}}}
        machine main()->u8 {{pick({flag})}}"""


def edit(arms, flag):
    return f"""data Cell [copy] {{value:u8;}}
        machine edit(cell:@mutable Cell,flag:bool) {{transition flag {{{arms}}}}}
        machine main()->u8 {{
            let mutable cell:Cell;
            cell.value=42;
            edit(@mutable cell,{flag});
            cell.value
        }}"""


PROGRAMS = [
    ("branch-local", pick("true->{let x:u8=42;x}, _->{let x:u8=7;x}", "true"), 42),
    ("fallback-local", pick("true->{let x:u8=7;x}, _->{let x:u8=42;x}", "false"), 42),
    ("ordered-stores", edit("true->{cell.value=13;cell.value=42;},_->{cell.value=7;}", "true"), 42),
    ("skipped-store", edit("true->{cell.value=7;},_->{}", "false"), 42),
    ("subjectless", """machine main()->u8 {
        transition {false->{let n:u8=7;n},_->{let n:u8=42;n}}
    }""", 42),
    ("constant", """machine main()->u8 {
        transition false {true->{let n:u8=7;n},_->{let n:u8=42;n}}
    }""", 42),
    ("sum", """data Switch [copy] {case On;case Off;}
        machine pick(s:Switch)->u8 {
            transition s {Switch::On->{let n:u8=42;n}, Switch::Off->{let n:u8=7;n}}
        }
        machine main()->u8 {pick(Switch::On)}""", 42),
    ("proved-result", """machine pick(flag:bool)->u8 ensures result<=42 {
        transition flag {true->{let n:u8=42;n},_->{7}}
    } machine main()->u8 {pick(true)}""", 42),
]
REFUSALS = [
    ("scope-ends", pick("true->{let x:u8=42;x},_->x", "true"), 1),
    ("unselected-invalid-type", """machine main()->u8 {
        transition true {true->{42},_->{let n:bool=3;7}}
    }""", 1),
    ("bad-tail", "machine main()->u8 {transition {_-> {let n:bool=false;n}}}", 1),
    ("missing-tail", "machine main()->u8 {transition {_-> {let n:u8=42;}}}", 1),
    ("immutable-store", "machine main()->u8 {let x:u8=7;transition {_-> {x=42;x}}}", 1),
    ("unselected-breaks-promise", """machine main()->u8 ensures result<=42 {
        transition true {true->{42},_->{let n:u8=7;43}}
    }""", 1),
    ("transfer-owes-proof", """machine main()->u8 ensures result<=42 {
        transition {_->next()} machine next()->u8 {7}
    }""", 2),
]


if __name__ == "__main__":
    run_cases(__doc__, PROGRAMS, REFUSALS)
