"""Resolve scalar constants in their owning type's namespace."""
from compiler_cases import run_cases
from independent.construct import encode


SIZE = "data Size [copy]{n:u8;} const Size::VALUE:u8=42;"
COST = "data Cost [copy]{n:u8;} const Cost::VALUE:u8=9;"


def application(declarations, result="Size::VALUE"):
    return declarations + " machine main()->u8{" + result + "}"


def imported(visibility):
    main = b'use {helper}/sizes.omg; machine main()->u8{ |sizes|::Size::VALUE }'
    library = ("public data Size [copy]{n:u8;} " + visibility + " const Size::VALUE:u8=42;").encode()
    return encode([("app", 0), ("helper", 0)], [(0, 1, "helper")], [(0, main), (1, library)],
                  0, b"main", paths=["main.omg", "sizes.omg"])[0]


PROGRAMS = (
    ("attached", application(SIZE), 42),
    ("same-member-two-carriers", application(COST + SIZE), 42),
    ("other-carrier", application(COST + SIZE, "Cost::VALUE"), 9),
    ("ordinary-namespace", application(SIZE + "const VALUE:u8=7;", "VALUE"), 7),
    ("service-in-package", application(SIZE + "boundary trait VALUE {}"), 42),
    ("attached-in-initializer", application(SIZE + "const FINAL:u8=Size::VALUE;", "FINAL"), 42),
    ("attached-forward-reference", application("const FINAL:u8=Size::VALUE;" + SIZE, "FINAL"), 42),
    ("public-imported-owner", imported("public"), 42),
    ("sum-owner", application("data Pick [copy]{case Some;case None;} const Pick::VALUE:u8=42;", "Pick::VALUE"), 42),
    ("case-elsewhere", application(SIZE + "data Pick [copy]{case VALUE;case Other;}"), 42),
)

REFUSALS = (
    ("sum-case-collision", application("data Pick [copy]{case Some;} const Pick::Some:u8=42;", "Pick::Some"), 1),
    ("bare-member", application(SIZE, "VALUE"), 1),
    ("wrong-owner", application(SIZE + "data Other [copy]{n:u8;}", "Other::VALUE"), 2),
    ("missing-owner", application("const Size::VALUE:u8=42;"), 1),
    ("duplicate-member", application(SIZE + "const Size :: VALUE:u8=7;"), 1),
    ("private-member", imported(""), 2),
    ("scoped-cycle", application("data Size [copy]{n:u8;} const Size::VALUE:u8=Size::VALUE;"), 1),
    ("untyped-member", application("data Size [copy]{n:u8;} const Size:: :u8=42;"), 1),
)


if __name__ == "__main__":
    run_cases(__doc__, PROGRAMS, REFUSALS)
