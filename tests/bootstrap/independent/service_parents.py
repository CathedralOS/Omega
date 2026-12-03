"""Compile boundary-parent reach through the Epsilon-written compiler and execute the accepted Alpha tapes."""
from compiler_cases import run_cases


def program(declarations, needed, allowed):
    return f"""{declarations}
        machine operation()->u8 reaches {needed} {{42}}
        machine main()->u8 reaches {allowed} {{operation()}}"""


CHAIN = "boundary trait Leaf: Middle {} boundary trait Middle: Root {} boundary trait Root {}"
DIAMOND = """boundary trait Root {}
    boundary trait Left:Root {} boundary trait Right:Root {}
    boundary trait Leaf:Left + Right {}"""
IMPORTED = "public boundary trait Root {}"
CROSS = """use part1.omg;
    boundary trait Child: |part1|::Root {}
    machine operation()->u8 reaches |part1|::Root {42}
    machine main()->u8 reaches Child {operation()}"""
PROGRAMS = (
    ("direct-parent", program(CHAIN, "Middle", "Leaf"), 42),
    ("transitive-parent", program(CHAIN, "Root", "Leaf"), 42),
    ("diamond", program(DIAMOND, "Left + Right + Root", "Leaf"), 42),
    ("repeated-parent", program(DIAMOND.replace("Left + Right", "Left + Right + Right"), "Root", "Leaf"), 42),
    ("imported-parent", (CROSS, IMPORTED), 42),
    ("package-private-parent", (CROSS, IMPORTED.replace("public ", "")), 42),
)
REFUSALS = (
    ("parent-cannot-grant-child", program(CHAIN, "Leaf", "Root"), 1),
    ("sibling", program(DIAMOND, "Left", "Right"), 1),
    ("disconnected", program(CHAIN + " boundary trait Other {}", "Other", "Leaf"), 1),
    ("public-child-private-parent", "boundary trait P {} public boundary trait C:P {} machine main()->u8{42}", 1),
    ("self-cycle", "boundary trait B:B {} machine main()->u8{42}", 1),
    ("cycle", "boundary trait B:C {} boundary trait C:B {} machine main()->u8{42}", 1),
    ("unknown-parent", "boundary trait B:Missing {} machine main()->u8{42}", 1),
    ("empty-parent", "boundary trait B: {} machine main()->u8{42}", 1),
    ("dangling-parent", "boundary trait B:X + {} machine main()->u8{42}", 1),
    ("empty-arguments", "boundary trait B:P<> {} machine main()->u8{42}", 1),
    ("unresolved-application", "boundary trait B:P<Policy> {} machine main()->u8{42}", 2),
    ("inherited-operation", "boundary trait P {machine act() reaches none;} boundary trait B:P {} machine main()->u8{42}", 2),
)


if __name__ == "__main__":
    run_cases(__doc__, PROGRAMS, REFUSALS)
