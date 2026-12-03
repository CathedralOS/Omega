#!/usr/bin/env python3
"""Prove return bounds before executing bootstrap-compiled Omega programs."""
from compiler_cases import run_cases


def result(bound, body):
    return f"machine main()->u8 ensures {bound} {{{body}}}"


def imported(value):
    return (
        "use part1.omg; machine main()->u8 { |part1|::bounded() }",
        f"public machine bounded()->u8 ensures result <= 42 {{ {value} }}",
    )


PROGRAMS = (
    ("equal-ceiling", result("result <= 42", "42"), 42),
    ("bounded-local", result("result < 43", "let answer:u8 = 42;answer"), 42),
    ("floor-and-ceiling", result("result >= 41 && result <= 42", "42"), 42),
    ("repeated-promises", result("result > 40 ensures result == 42", "42"), 42),
    ("declaring-file", imported(42), 42),
    ("promise-on-nested-state", """machine main()->u8 {inner()
        machine inner()->u8 ensures result <= 42 {42}}""", 42),
    ("proved-from-input", """machine limit(n:u8)->u8 requires n <= 42 ensures result <= 42 {n}
        machine main()->u8 {limit(37)}""", 37),
    ("argument-length", """machine length()->u64 ensures result <= 4096 {0}
        machine main()->u8 {match length() == 0 {true -> 42, _ -> 1}}""", 42),
)
REFUSALS = (
    ("false-ceiling", result("result <= 41", "42"), 1),
    ("false-floor", result("result >= 43", "42"), 1),
    ("second-promise-false", result("result <= 42 ensures result < 42", "42"), 1),
    ("later-conjunct-false", result("result >= 42 && result < 42", "42"), 1),
    ("different-file-false", imported(43), 1),
    ("shadow-does-not-prove", """machine lie(result:u8)->u8 ensures result <= 1 {42}
        machine main()->u8 {lie(0)}""", 1),
    ("unknown-identity", """machine unknown(n:u8)->u8 ensures result < 42 {n}
        machine main()->u8 {unknown(99)}""", 2),
    ("transition-breaks-promise", result("result <= 1", "transition {_ -> 42}"), 1),
    ("non-result-clause", """machine identity(n:u8)->u8 ensures n <= 42 {n}
        machine main()->u8 {identity(99)}""", 2),
    ("empty-unsigned-interval", result("result < 0", "0"), 1),
)


if __name__ == "__main__":
    run_cases(__doc__, PROGRAMS, REFUSALS)
