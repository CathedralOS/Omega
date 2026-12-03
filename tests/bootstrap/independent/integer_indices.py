"""Check fixed-array bounds using the index expression's own integer carrier."""
from compiler_cases import run_cases


def at(kind, value):
    return (f"machine main()->u8{{let items:[u8;3]=[3,42,7];"
            f"let i:{kind}={value};items[i]}}")


def guarded(kind, clause, entry):
    return (f"machine read(i:{kind})->u8 requires {clause} "
            "{let mutable items:[u8;3];items[i]=42;items[i]} "
            f"machine main()->u8{{read({entry})}}")


PROGRAMS = (
    ("byte-index", at("u8", "1"), 42),
    ("subword-index", at("u7", "1"), 42),
    ("word-index", at("u32", "1"), 42),
    ("signed-index", at("i32", "1"), 42),
    ("wide-index", at("u64", "1"), 42),
    ("guarded-word-write", guarded("u32", "i<3", "2"), 42),
    ("guarded-byte-write", guarded("u8", "i<3", "1"), 42),
)
REFUSALS = (
    ("boolean-index", at("bool", "true"), 1),
    ("past-end", guarded("u32", "i<3", "3"), 2),
    ("signed-negative", at("i32", "-1"), 2),
    ("signed-upper-only", guarded("i32", "i<3", "-1"), 2),
    ("one-past-literal", "machine main()->u8{let items:[u8;3]=[1,2,3];items[3u8]}", 1),
    ("mutable-index-changed", "machine main()->u8 {let items:[u8;3]=[1,2,3];"
        "let mutable i:u32=1;i=3;items[i]}", 2),
)


if __name__ == "__main__":
    run_cases(__doc__, PROGRAMS, REFUSALS)
