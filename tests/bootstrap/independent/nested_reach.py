"""Check reach on exact nested machine calls and transfers with the seed-built compiler."""
from compiler_cases import run_cases


def main_machine(ceiling, body):
    return f"boundary trait Device {{}} machine main()->u8 {ceiling} {{{body}}}"


FORWARD = """transition { _ -> relay() }
    machine relay()->u8 { leaf() }
    machine leaf()->u8 reaches Device terminates? {42}"""
CALL = """let value:u8 = leaf(); value
    machine leaf()->u8 reaches Device {42}"""
UNUSED = """42
    machine unused()->u8 reaches Device {perform()}
    machine perform()->u8 reaches Device {17}"""
CROSS = ("use part1.omg; machine main()->u8 reaches |part1|::Device {|part1|::start()}",
         "public boundary trait Device {} public machine start()->u8 reaches Device {"
         "helper() machine helper()->u8 reaches Device {42}}")
CYCLE = """transition { _ -> first(true) }
    machine first(done:bool)->u8 {transition done {true -> leaf(), _ -> second()}}
    machine second()->u8 {transition { _ -> first(true) }}
    machine leaf()->u8 reaches Device {42}"""


PROGRAMS = (
    ("nested-transfer", main_machine("reaches Device", FORWARD), 42),
    ("nested-call", main_machine("", CALL), 42),
    ("uncalled-sibling", main_machine("reaches none", UNUSED), 42),
    ("inferred-sibling-cycle", main_machine("reaches Device", CYCLE), 42),
    ("distinct-source-units", CROSS, 42),
    ("repeated-local-clauses", main_machine("reaches Device",
        CALL.replace("reaches Device", "reaches none reaches Device")), 42),
)
REFUSALS = (
    ("entry-transfer-ceiling", main_machine("reaches none", FORWARD), 1),
    ("entry-call-ceiling", main_machine("reaches none", CALL), 1),
    ("inner-ceiling", main_machine("reaches Device", FORWARD.replace("relay()->u8 {", "relay()->u8 reaches none {")), 1),
    ("uninvoked-body-still-checked", main_machine("reaches Device", UNUSED.replace("unused()->u8 reaches Device", "unused()->u8 reaches none")), 1),
    ("wrong-service", "boundary trait Other {} " + main_machine("reaches Other", CALL), 1),
    ("unknown-nested-service", main_machine("reaches Device", CALL.replace("reaches Device", "reaches Missing")), 1),
    ("cross-unit-ceiling", (CROSS[0].replace("reaches |part1|::Device", "reaches none"), CROSS[1]), 1),
    ("sibling-cycle-ceiling", main_machine("reaches none", CYCLE), 1),
)


if __name__ == "__main__":
    run_cases(__doc__, PROGRAMS, REFUSALS)
