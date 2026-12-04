"""Check static machine binders through the independent construction request."""
import argparse
from pathlib import Path
import struct
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from compiled import execute
from construct import encode


ENTRY = b"machine main()->u8 {42}"
GENERIC = b"public machine read<const Raw: Operations, const Limit: u64>(value:u8)->u8 {value}"
NESTED = b"machine outer()->u8 {42 machine nested<const Limit:u64>() {}}"


def cases():
    # The signature checker must see the binder. Discarding it would compile
    # a generic as an ordinary machine and lose the identity of its arguments.
    yield "applied-owner-value", [b"machine read()->u8{42} machine main()->u8{Missing::<u8>::read()}"], 0, 2, b"Missing"
    yield "applied-owner-statement", [b"machine note(){} machine main()->u8{Missing::<u8>::note();42}"], 0, 2, b"Missing"
    yield "applied-owner-nested", [b"machine read()->u8{42} machine id(x:u8)->u8{x} machine main()->u8{id(Missing::<u8>::read())}"], 0, 2, b"Missing"
    yield "may-suspend", [b"machine main()->u8 suspends? {42}"], 0, 2, b"suspends?"
    yield "must-suspend", [b"machine main()->u8 suspends {42}"], 0, 2, b"suspends"
    yield "nested-suspension", [b"machine main()->u8 {42 machine nested() suspends? {}}"], 0, 2, b"suspends?"
    yield "opaque-type-binder", [b"public boundary data Raw<T>;" + ENTRY], 0, 2, b"T>"
    yield "opaque-second-list", [b"public boundary data Raw<T><U>;" + ENTRY], 0, 1, b"<U>"
    yield "opaque-duplicate-binder", [b"public boundary data Raw<T,T>;" + ENTRY], 0, 1, b"T>"
    yield "uninstantiated-type", [b"machine identity<T>(x:T)->T {x}" + ENTRY], 0, 2, b"T>"
    yield "domain-family", [b"public domain<T> T::Rank requires true;" + ENTRY], 0, 2, b"domain"
    yield "duplicate-type", [b"domain<T,T> T::Rank;" + ENTRY], 0, 1, b"T>"
    yield "mixed-duplicate", [b"machine bad<T,const T:u8>() {}" + ENTRY], 0, 1, b"T:u8"
    yield "root", [GENERIC + ENTRY], 0, 2, b"Raw:"
    yield "separate-file", [ENTRY, GENERIC], 1, 2, b"Raw:"
    yield "without-ordinary-parameters", [b"machine pick<const V:u8> ->u8 {42}" + ENTRY], 0, 2, b"V:"
    yield "nested", [NESTED + ENTRY], 0, 2, b"Limit:"
    ranked = b"machine outer()->u8 {42 machine nested(bytes:@[u8]) terminates by bytes -> Slice::Length {}}"
    yield "nested-ranking-witness", [ranked + ENTRY], 0, 2, b"terminates by"
    yield "duplicate", [b"machine bad<const N:u32,const N:u8>() {}" + ENTRY], 0, 1, b"N:u8"
    yield "retired-receiver", [b"machine bad(@mutable self) {}" + ENTRY], 0, 1, b"self"
    yield "missing-type", [b"machine bad<const N:>() {}" + ENTRY], 0, 1, b">"
    yield "duplicate-list", [b"machine bad<const N:u8><const M:u8>() {}" + ENTRY], 0, 1, b"<const M"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("constructor", type=Path)
    args = parser.parse_args()
    for name, units, unit, status, anchor in cases():
        paths = ["main.omg", "library.omg"][:len(units)]
        request, _, _, rows = encode([("app", 0)], [], [(0, source) for source in units],
                                    0, b"main", paths=paths)
        code, output = execute(args.constructor.resolve(), request)
        coordinate = rows[unit][1] + units[unit].index(anchor)
        assert (code, output) == (0, struct.pack("<BII", 0, status, coordinate)), (name, output)
        print(f"{name}: passed", flush=True)


if __name__ == "__main__":
    main()
