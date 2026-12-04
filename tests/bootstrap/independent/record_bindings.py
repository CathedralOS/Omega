"""Compile irrefutable named record bindings and replay their saved subjects."""
from compiler_cases import run_cases
from construct import encode


PAIR = """
data Pair [copy] { left: u8; right: u8; }
machine pair() -> Pair { Pair { left: 2, right: 40 } }
"""


def program(body):
    return PAIR + "machine main() -> u8 { " + body + " }"


def linked_records():
    main = """
use {lib}/item.omg;
data Pair [copy] { left: u8; right: u8; }
machine main() -> u8 {
    let Pair { right as high, left as low } = Pair { left: 1, right: 40 };
    high | low | |item|::low()
}
"""
    library = """
public data Other [copy] { high: u8; low: u8; }
public machine low() -> u8 {
    let Other { low as bit, high as _ } = Other { high: 16, low: 2 };
    bit
}
"""
    return encode([("app", 0), ("lib", 1)], [(0, 1, "lib")],
                  [(0, main.encode()), (1, library.encode())], 0, b"main",
                  paths=["main.omg", "item.omg"])[0]


PROGRAMS = [
    ("inferred-head", program("let { left, right } = pair(); left | right"), 42),
    ("named-head", program("let Pair { right as high, left as low } = pair(); high | low"), 42),
    ("waived-field", program("let { left as _, right as high } = pair(); high"), 40),
    ("explicit-rest", program("let { left as low, .., } = pair(); low"), 2),
    ("per-file-fields", linked_records(), 43),
    ("evaluate-once", PAIR + """
data Count { value: u8; }
machine next(counter: @mutable Count) -> Pair {
    counter.value = counter.value +% 1;
    Pair { left: counter.value, right: 40 }
}
machine main() -> u8 {
    let mutable count: Count;
    count.value = 1;
    let { left, right } = next(@mutable count);
    match count.value == 2 { true -> left | right, _ -> 7 }
}
""", 42),
]
REFUSALS = [
    ("missing-field", program("let { left } = pair(); left"), 1),
    ("repeated-member", program("let { left, left as other } = pair(); left"), 1),
    ("unknown-member", program("let { absent, .. } = pair(); absent"), 1),
    ("repeated-binding", program("let { left as x, right as x } = pair(); x"), 1),
    ("tested-field", program("let { left: 2, right } = pair(); right"), 1),
    ("after-rest", program("let { .., right } = pair(); right"), 1),
    ("unproved-move", program("let value: Pair = pair(); let { left, right } = move value; left | right"), 2),
]

if __name__ == "__main__":
    run_cases(__doc__, PROGRAMS, REFUSALS)
