"""Resolve scalar and nominal aliases in the source unit that declares each target."""
from compiler_cases import encode, run_cases


def library(app, types):
    return encode([("app", 0), ("types", 0)], [(0, 1, "types")],
                  [(0, ("use {types}/items.omg;" + app).encode()), (1, types.encode())],
                  0, b"main", paths=["main.omg", "items.omg"])[0]


ENTRY = "machine main()->u8{42}"
PROGRAMS = [
    ("forward-chain", "data Result = Byte; machine id(v:Byte)->Result{v}"
     "machine main()->u8{id(42)} data Byte=u8;", 42),
    ("imported-chain", library("data Result=|items|::Word; machine main()->Result{42}",
                              "public data Word=Byte;public data Byte=u8;"), 42),
    ("sum-constructor", "data Mode [copy]{case First;case Second;} data State=Mode;"
     "machine choose(x:State)->u8{match x==Mode::Second {true->42,_->7}}"
     "machine main()->u8{choose(State::Second)}", 42),
    ("record-constructor", "data Number [copy]{value:u8;} data Alias=Number;"
     "machine use_number(n:Number)->u8{n.value} machine main()->u8{use_number(Alias{value:42})}", 42),
    ("nominal-record", "data Number{value:u8;} data Alias=Number;"
     "machine main()->u8{let mutable x:Alias;x.value=42;x.value}", 42),
]
REFUSALS = [
    ("integer-name-reserved", "data u651=u8;" + ENTRY, 1),
    ("property-awaits-checking", "data Byte [copy]=u8;" + ENTRY, 2),
    ("cyclic", "data First=Second;data Second=Third;data Third=First;" + ENTRY, 1),
    ("duplicate", "data Same=u8;data Same=u32;" + ENTRY, 1),
    ("nominal-collision", "data Same{value:u8;}data Same=u8;" + ENTRY, 1),
    ("private-target", "data Byte=u8;public data Published=Byte;" + ENTRY, 1),
    ("private-signature", "data Byte=u8;public machine exposed(x:Byte)->u8{x}" + ENTRY, 1),
    ("private-import", library("data Alias=|items|::Byte;machine main()->Alias{42}", "data Byte=u8;"), 2),
    ("array-target", "data Bytes=[u8;2];" + ENTRY, 2),
    ("applied-target", "data Bytes=Buffer<u8>;" + ENTRY, 2),
    ("missing-target", "data Bad=;" + ENTRY, 1),
    ("missing-semicolon", "data Bad=u8 " + ENTRY, 1),
]

if __name__ == "__main__":
    run_cases(__doc__, PROGRAMS, REFUSALS)
