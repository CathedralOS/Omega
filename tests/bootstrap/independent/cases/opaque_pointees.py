"""Check reference-only opaque declarations with an Epsilon-built Omega compiler."""
from compiler_cases import ROOT, fixture_cases, run_cases


def linux_process_arguments():
    source = (ROOT / "source/library/system/arguments/platforms/linux/arguments.omg").read_text()
    table = source.index("public boundary data ArgumentTable;")
    record = source.index("public data Arguments {", table)
    declarations = source[table:source.index("\n}", record) + 2]
    consumer = ("use part1.omg; machine observe(args:@|part1|::Arguments)->u8{42} "
                "machine forward(args:@|part1|::Arguments)->u8{observe(args)} machine main()->u8{42}")
    return consumer, declarations


if __name__ == "__main__":
    programs, refusals = fixture_cases(ROOT / "tests/fixtures/bootstrap/compiler_cases/opaque_pointees")
    programs.insert(0, ("linux-process-arguments", linux_process_arguments(), 42))
    run_cases(__doc__, programs, refusals)
