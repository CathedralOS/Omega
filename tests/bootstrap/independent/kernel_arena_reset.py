"""Build the complete production term and universe-level modules and run them on Alpha."""
from compiler_cases import ROOT, encode, run_cases


def kernel_request():
    kernel = ROOT / "source/subsystems/compiler/math-kernel"
    driver = (ROOT / "tests/fixtures/bootstrap/kernel_terms/pass/complete/main.omg").read_bytes()
    packet, _, _, _ = encode(
        [("app", 0), ("kernel", 1)], [(0, 1, "kernel")],
        [(0, driver), (1, (kernel / "term.omg").read_bytes()), (1, (kernel / "levels.omg").read_bytes())],
        0, b"main", paths=["main.omg", "term.omg", "levels.omg"],
    )
    return packet


if __name__ == "__main__":
    run_cases(__doc__, (("kernel-terms", kernel_request(), 42),), ())
