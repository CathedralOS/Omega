#!/usr/bin/env python3
"""Compile conditional statements and execute only the selected arm on Alpha."""
from compiler_cases import run_cases


def selection(condition):
    return f"""data Counter {{ value:u8; }}
        machine put(counter:@mutable Counter, value:u8) {{ counter.value = value; }}
        machine main()->u8 {{
            let mutable counter:Counter;
            match {condition} {{
                true -> {{ let value:u8 = 41; put(@mutable counter, value); }},
                _ -> {{ let value:u8 = 42; counter.value = value; }},
            }};
            counter.value
        }}"""


NESTED = """machine main()->u8 {
    let mutable result:u8 = 1;
    match true {
        true -> {
            match false { true -> {result=3;}, _ -> {result=42;} };
        },
        _ -> {result=4;}
    };
    result
}"""

PROGRAMS = (
    ("true-arm", selection("true"), 41),
    ("false-arm", selection("false"), 42),
    ("nested-arm", NESTED, 42),
    ("skipped-inner-match", NESTED.replace("match true", "match false"), 4),
    ("empty-block", "machine main()->u8 {match true {true->{}, _->{}};42}", 42),
    ("subject-once", """data State{flag:bool; value:u8;}
        machine toggle(st:@mutable State)->bool {st.flag = !st.flag;st.flag}
        machine main()->u8 {
            let mutable st:State;
            match toggle(@mutable st) {true->{st.value=42;}, _->{st.value=1;}};
            match st.flag {true->st.value, _->2}
        }""", 42),
    ("conditional-write", """data Cell{value:u8;}
        machine set(cell:@mutable Cell, value:u8) {
            match cell.value == 0 {true->{ cell.value = value; }, _->{}};
        }
        machine main()->u8 {let mutable cell:Cell;set(@mutable cell,42);set(@mutable cell,1);cell.value}
    """, 42),
)
REFUSALS = (
    ("sibling-local", selection("true").replace("let value:u8 = 42; ", ""), 1),
    ("escaped-local", selection("true").replace("counter.value\n", "value\n"), 1),
    ("immutable-destination", NESTED.replace("let mutable result", "let result"), 1),
    ("ill-typed-skipped-arm", NESTED.replace("result=4;", "result=true;"), 1),
    ("non-boolean-subject", NESTED.replace("match true", "match 7"), 1),
    ("absent-separator", NESTED.replace("},\n        _", "}\n        _"), 2),
)

if __name__ == "__main__":
    run_cases(__doc__, PROGRAMS, REFUSALS)
