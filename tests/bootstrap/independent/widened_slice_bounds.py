"""Check widening an unsigned index across guards, calls and slice reads."""

from compiler_cases import run_cases

PROGRAM = """
data Buffer { bytes: [u8;3]; }

machine inspect(bytes:@[u8], index:u32)->u8
requires (index as u64) < bytes.length {
    bytes[index as u64]
}

machine route(bytes:@[u8], index:u32)->u8 {
    transition (index as u64) < bytes.length {
        true -> in_bounds(bytes,index), _ -> 7
    }
    machine in_bounds(bytes:@[u8], index:u32)->u8
    requires (index as u64) < bytes.length { inspect(bytes,index) }
}

machine main()->u8 {
    let mutable buffer:Buffer;
    buffer.bytes[0]=7; buffer.bytes[1]=42; buffer.bytes[2]=1;
    route(@buffer.bytes[..],1)
}
"""

# The term kernel reads a u16 level at a u32 index. Use distinct high bytes
# to distinguish an element offset from a byte offset in the emitted load.
LEVELS = """
data Levels { values:[u16;3]; }
machine read(levels:@[u16], index:u32)->u16
requires (index as u64) < levels.length {
    levels[index as u64]
}
machine main()->u8 {
    let mutable levels:Levels;
    levels.values[0]=7; levels.values[1]=513; levels.values[2]=1;
    match read(@levels.values[..],1) { 513 -> 42, _ -> 1 }
}
"""

PROGRAMS = (
    ("packed-level", LEVELS, 42),
    ("forward", PROGRAM, 42),
    ("length", PROGRAM.replace("[..],1)", "[..],3)"), 7),
    ("maximum", PROGRAM.replace("[..],1)", "[..],4294967295)"), 7),
    ("byte-index", PROGRAM.replace("index:u32", "index:u8"), 42),
)
REFUSALS = (
    ("inclusive-element", PROGRAM.replace("< bytes.length {\n    bytes", "<= bytes.length {\n    bytes"), 2),
    ("wrong-index", PROGRAM.replace("true -> in_bounds(bytes,index)", "true -> in_bounds(bytes,4294967295)"), 2),
    ("false-branch", PROGRAM.replace("true -> in_bounds(bytes,index), _ -> 7", "true -> 7, _ -> in_bounds(bytes,index)"), 2),
    ("unjustified-successor", PROGRAM.replace("    bytes[index", "    let next:u32=index+1; bytes[index"), 2),
    ("signed-index", PROGRAM.replace("index:u32", "index:i32"), 2),
    ("narrowed-index", PROGRAM.replace("(index as u64) < bytes.length", "(index as u8) < bytes.length"), 2),
    ("different-slice", PROGRAM.replace("inspect(bytes:@[u8],", "inspect(other:@[u8], bytes:@[u8],")
        .replace("    bytes[index", "    other[index").replace("inspect(bytes,index)", "inspect(bytes,bytes,index)"), 2),
)

if __name__ == "__main__":
    run_cases(__doc__, PROGRAMS, REFUSALS)
