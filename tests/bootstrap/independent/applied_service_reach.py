"""Check identity of boundary declarations and each named reach operand."""
from compiler_cases import run_cases
from construct import encode


def linked_generic():
    return encode([("app", 0), ("lib", 1)], [(0, 1, "lib")], [
        (0, b"use {lib}/port.omg; machine main()->u8 reaches |port|::Port<u8> {42}"),
        (1, b"public boundary trait Port<T> {}"),
    ], 0, b"main", paths=["main.omg", "port.omg"])[0]


PROGRAMS = [
    ("two-markers", "boundary trait A {} boundary trait B {} machine main()->u8 reaches A + B {42}", 42),
    ("explicit-none", "machine main()->u8 reaches none {42}", 42),
]
REFUSALS = [
    ("no-erased-owner", "public boundary trait Port<T> {} machine main()->u8 {42}", 2),
    ("no-erased-reach", "boundary trait Port {} machine main()->u8 reaches Port<u8> {42}", 2),
    ("second-operand", "boundary trait A {} boundary trait Port {} machine main()->u8 reaches A, Port<u8> {42}", 2),
    ("generic-host-name", "public boundary trait Console<T> {} machine main()->u8 {42}", 2),
    ("linked-application", linked_generic(), 2),
    ("duplicate-binder", "boundary trait Port<T, T> {} machine main()->u8 {42}", 1),
]


if __name__ == "__main__":
    run_cases(__doc__, PROGRAMS, REFUSALS)
