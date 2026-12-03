"""Exercise per-state crash contracts over calls and terminal transfers on Alpha."""

import signal
from pathlib import Path

from compiler_cases import run_cases
from construct import encode


ROOT = Path(__file__).resolve().parents[3]


def wire_program(raw_byte):
    entry = (ROOT / "tests/bootstrap/independent/fixtures/wire/resultless.omg").read_bytes()
    assert entry.count(b"bytes(42") == 1
    entry = entry.replace(b"bytes(42", f"bytes({raw_byte}".encode())
    codec = (ROOT / "source/foundation/wire/codec.omg").read_bytes()
    return encode([("app", 0), ("wire", 0)], [(0, 1, "wire")], [(0, entry), (1, codec)],
                  0, b"main", paths=["main.omg", "codec.omg"])[0]


def contract(causes):
    return " ".join("crashes? " + cause for cause in causes)


def relay(callee, caller):
    return (
        f"use part1.omg; machine main()->u8 {contract(caller)} {{dispatch() "
        f"machine dispatch()->u8 {contract(caller)} {{transition {{_->|part1|::read()}}}}}}",
        f"public machine read()->u8 {contract(callee)} {{42}}",
    )


PROGRAMS = (
    ("wire-return", wire_program(42), 0),
    ("wire-trap", wire_program(43), -signal.SIGILL),
    ("no-routes", relay([], []), 42),
    ("trap", relay(["Trap"], ["Trap"]), 42),
    ("abort", relay(["Abort"], ["Abort"]), 42),
    ("both", relay(["Abort", "Trap"], ["Trap", "Abort"]), 42),
    ("unused-must-crash", "machine main()->u8 {42 machine fail()->u8 crashes Trap {crash Trap;}}", 42),
)
REFUSALS = (
    ("unreported-abort", relay(["Abort"], []), 2),
    ("wrong-cause", relay(["Trap"], ["Abort"]), 2),
    ("missing-one-cause", relay(["Abort", "Trap"], ["Trap"]), 2),
    ("private-direct", "machine main()->u8 {42} machine unused()->u8 {crash Trap;}", 1),
    ("nested-direct", "machine main()->u8 {42 machine fail()->u8 {crash Trap;}}", 1),
    ("must-may-return", "machine main()->u8 crashes Trap {42}", 2),
    ("must-wrong-cause", "machine main()->u8 crashes Abort {crash Trap;}", 2),
    ("retired-empty", "machine main()->u8 crashes none {42}", 1),
    ("unknown-cause", "machine main()->u8 crashes? Panic {42}", 1),
)


if __name__ == "__main__":
    run_cases(__doc__, PROGRAMS, REFUSALS)
