"""Exercise per-state crash contracts over calls and terminal transfers on Alpha."""

import signal

from compiler_cases import ROOT, fixture_cases, run_cases
from construct import encode


def wire_program(raw_byte):
    entry = (ROOT / "tests/bootstrap/independent/fixtures/wire/resultless.omg").read_bytes()
    assert entry.count(b"bytes(42") == 1
    entry = entry.replace(b"bytes(42", f"bytes({raw_byte}".encode())
    codec = (ROOT / "source/foundation/wire/codec.omg").read_bytes()
    return encode([("app", 0), ("wire", 0)], [(0, 1, "wire")], [(0, entry), (1, codec)],
                  0, b"main", paths=["main.omg", "codec.omg"])[0]


if __name__ == "__main__":
    programs, refusals = fixture_cases(ROOT / "tests/fixtures/bootstrap/compiler_cases/crash_routes")
    wire = [("wire-return", wire_program(42), 0), ("wire-trap", wire_program(43), -signal.SIGILL)]
    run_cases(__doc__, wire + programs, refusals)
