"""Check source multiplicity before constructing records and sums on Alpha."""
from compiler_cases import run_cases


ENTRY = " machine main()->u8{42}"
PROGRAMS = [
    ("copy-with-trailing-comma", "data Message [copy,]{byte:u8;}" + ENTRY, 42),
]
REFUSALS = [
    ("conflicting-properties", "data Message [copy,linear]{byte:u8;}" + ENTRY, 1),
    ("repeated-linear", "data Message [linear,linear]{byte:u8;}" + ENTRY, 1),
    ("linear-record-needs-custody", "data Receipt [linear]{byte:u8;}" + ENTRY, 2),
    ("linear-sum-needs-custody", "data Receipt [linear]{case Empty;case Full(byte:u8);}" + ENTRY, 2),
]


if __name__ == "__main__":
    run_cases(__doc__, PROGRAMS, REFUSALS)
