"""Check the value, scope and obligations of nested Boolean match arms."""
from compiler_cases import run_cases


def nested(outer, inner, flags=("false", "true")):
    return f"""
machine choose(outer: bool, inner: bool) -> u8 ensures result <= 42 {{
    {outer} outer {{
        true -> {{ let answer: u8 = 7; answer }},
        _ -> {inner}
    }}
}}
machine main() -> u8 {{ choose({flags[0]}, {flags[1]}) }}
"""


INNER = "match inner { true -> { let base: u8 = 42; base }, _ -> 9 }"
NESTED_BLOCK = "{ let base: u8 = 42; match inner { true -> { base }, _ -> 40 } }"

PROGRAMS = [
    ("match-default-nested-true", nested("match", INNER), 42),
    ("match-default-nested-false", nested("match", INNER, ("false", "false")), 9),
    ("match-skips-default", nested("match", INNER, ("true", "false")), 7),
    ("transition-result", nested("transition", NESTED_BLOCK), 42),
    ("transition-other-result", nested("transition", NESTED_BLOCK, ("false", "false")), 40),
    ("match-block-result", nested("match", NESTED_BLOCK), 42),
    ("two-bare-defaults", nested("match", INNER.replace("_ -> 9", "_ -> match outer { true -> { 2 }, _ -> 9 }"), ("false", "false")), 9),
    ("ordinary-expression-continues", """machine choose(a:bool,b:bool)->u8 {
        match a {true->{7}, _->match b {true->2,_->4} | 8}
    } machine main()->u8 {choose(false,true)}""", 10),
    ("unit-join", """data Trace {value:u8;}
    machine record(t:@mutable Trace, a:bool, b:bool) {
        transition a {true->{ match b {true->{t.value=42;},_->{}} },_ -> {}}
    }
    machine main()->u8 {let mutable t:Trace; record(@mutable t,true,true); t.value}""", 42),
]
REFUSALS = [
    ("wrong-type", nested("match", INNER.replace("_ -> 9", "_ -> false")), 1),
    ("contract-on-unselected-leaf", nested("match", INNER.replace("_ -> 9", "_ -> 43")), 1),
    ("scope-ended", nested("match", INNER.replace("_ -> 9", "_ -> base")), 1),
    ("missing-result", nested("transition", NESTED_BLOCK.replace("base", "")), 1),
]


if __name__ == "__main__":
    run_cases(__doc__, PROGRAMS, REFUSALS)
