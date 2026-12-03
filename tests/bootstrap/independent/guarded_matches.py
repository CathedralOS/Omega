#!/usr/bin/env python3
"""Compile predicate matches and run their selected paths on Alpha."""
from compiler_cases import run_cases


def root(entry, root_value, declaration):
    return f"""machine next_root(entry:bool, root:u8, did:u8)->u8 {{
        match {{!entry -> root, root == 0 -> did, _ -> 51}}
    }}
    machine main()->u8 {{next_root({entry}, {root_value}, {declaration})}}"""


def value(expression):
    return "machine main()->u8 {" + expression + "}"


def marked(first):
    return f"""data Cell {{ visited:bool; }}
    machine mark(cell:@mutable Cell)->bool {{cell.visited = true;true}}
    machine main()->u8 {{
        let mutable cell:Cell;
        let choice:u8 = match {{{first} -> 41, mark(@mutable cell) -> 42, _ -> 1}};
        match cell.visited {{true -> choice, _ -> 7}}
    }}"""


def conditional_match(outer, inner):
    return f"""machine choose(a:bool,b:bool)->u8 {{
        transition a {{ true -> match (b) {{true -> 42, _ -> 7}}, _ -> 9 }}
    }} machine main()->u8 {{choose({outer},{inner})}}"""


def rounded(high, low, sticky):
    # The hosted lexer's subnormal rounding branch starts its match subject
    # with a parenthesized comparison. The following operator is still part of it.
    return f"""machine round(high:u64, low:u64, sticky:bool)->u8 {{
        transition {{ _ -> match (high > 9223372036854775808u64) ||
            (high == 9223372036854775808u64 && (low != 0 || sticky)) {{
                true -> 42, _ -> 7
            }}
        }}
    }}
    machine main()->u8 {{round({high}u64,{low}u64,{sticky})}}"""


PROGRAMS = (
    ("match-in-selected-arm", conditional_match("true", "true"), 42),
    ("inner-default", conditional_match("true", "false"), 7),
    ("outer-default", conditional_match("false", "true"), 9),
    ("above-midpoint", rounded(2**63 + 1, 0, "false"), 42),
    ("exact-midpoint", rounded(2**63, 0, "false"), 7),
    ("sticky-midpoint", rounded(2**63, 0, "true"), 42),
    ("first-match", root("false", 9, 33), 9),
    ("second-match", root("true", 0, 33), 33),
    ("fallback", root("true", 9, 33), 51),
    ("fallback-only", value("match {_ -> 42}"), 42),
    ("nested-value", value("match {true -> match {false -> 7, _ -> 42}, _ -> 1}"), 42),
    ("nested-predicate", value("match {match {false -> false, _ -> true} -> 42, _ -> 1}"), 42),
    ("skip-later-effect", marked("true"), 7),
    ("take-later-effect", marked("false"), 42),
)
REFUSALS = (
    ("unreachable-bad-predicate", value("match {true -> 42, 7 -> 1, _ -> 2}"), 1),
    ("unreachable-bad-arm", value("match {true -> 42, false -> true, _ -> 2}"), 1),
    ("bad-fallback", value("match {true -> 42, _ -> true}"), 1),
    ("missing-fallback", value("match {true -> 42}"), 2),
    ("guard-after-fallback", value("match {_ -> 42, true -> 1}"), 2),
)


if __name__ == "__main__":
    run_cases(__doc__, PROGRAMS, REFUSALS)
