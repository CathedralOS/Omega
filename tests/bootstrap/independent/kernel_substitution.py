"""Build the maintained substitution, term and level modules and exercise capture avoidance."""
from compiler_cases import ROOT, encode, run_cases


def substitution_request():
    kernel = ROOT / "source/subsystems/compiler/math-kernel"
    driver = ROOT / "tests/fixtures/bootstrap/kernel_terms/pass/substitution/main.omg"
    modules = ["subst.omg", "term.omg", "levels.omg"]
    sources = [(0, driver.read_bytes()), *((1, (kernel / name).read_bytes()) for name in modules)]
    return encode([("app", 0), ("kernel", 1)], [(0, 1, "kernel")], sources,
                  0, b"main", paths=["main.omg", *modules])[0]


if __name__ == "__main__":
    run_cases(__doc__, (("kernel-substitution", substitution_request(), 42),), ())
