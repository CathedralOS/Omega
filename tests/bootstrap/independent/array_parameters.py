"""Check by-value fixed arrays across a source-package boundary."""
from compiler_cases import encode, run_cases


def product(body, library):
    caller = "use {packets}/read.omg; machine main()->u8{" + body + "}"
    return encode([("app", 0), ("packets", 0)], [(0, 1, "packets")],
                  [(0, caller.encode()), (1, library.encode())], 0, b"main",
                  paths=["main.omg", "read.omg"])[0]


reader = ("public machine read(words:[u32;2])->u8{"
          "match words[0]==41 && words[1]==42 {true->42,_->7}}")
words = "let mutable words:[u32;2]=[41,42];"
cells = "let cells:[|read|::Cell;2]=[|read|::Cell{x:41},|read|::Cell{x:42}];"
cell_type = "public data Cell [copy]{x:u32;}"
cell_reader = ("public machine read(cells:[Cell;2])->u8{"
               "match cells[0].x==41 && cells[1].x==42 {true->42,_->7}}")
snapshot = ("public machine read(copy:[u32;2],original:@mutable [u32;2])->u8{"
            "original[1]=7;match copy[1]==42 && original[1]==7 {true->42,_->7}}")

programs = [
    ("array-value", product(words + "|read|::read(words)", reader), 42),
    ("literal", product("|read|::read([41,42])", reader), 42),
    ("field", product("let box:|read|::Pair=|read|::Pair{words:[41,42]};|read|::read(box.words)",
                      "public data Pair [copy]{words:[u32;2];}" + reader), 42),
    ("nominal-elements", product(cells + "|read|::read(cells)", cell_type + cell_reader), 42),
    ("snapshot-before-mutation", product(words + "|read|::read(words,@mutable words)", snapshot), 42),
]
refusals = [
    ("wrong-length", product(words + "|read|::read(words)", reader.replace("u32;2", "u32;3")), 1),
    ("wrong-width", product(words + "|read|::read(words)", reader.replace("u32;2", "u16;2")), 1),
    ("different-nominal-type", product(cells + "|read|::read(cells)",
        cell_type + cell_type.replace("Cell", "Other") + cell_reader.replace("Cell;", "Other;")), 1),
    ("affine-element", product(cells + "|read|::read(cells)", cell_type.replace(" [copy]", "") + cell_reader), 2),
    ("duplicate-signature", product(words + "|read|::read(words)", reader + reader), 1),
    ("duplicate-nested-signature", product("|read|::read([41,42])",
        "public machine read(words:[u32;2])->u8{42 "
        "machine same(a:[u32;2])->u8{7} machine same(b:[u32;2])->u8{7}}"), 1),
]

if __name__ == "__main__":
    run_cases(__doc__, programs, refusals)
