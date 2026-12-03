"""Compile subword values, cross-width checks and array storage used by LevelArena."""
from compiler_cases import run_cases

PROGRAMS = [
    ("arena", """data Arena [copy] { left:[u16;512]; right:[u16;512]; count:u16; }
       machine main()->u8 { let mutable arena:Arena; arena.left[511]=65535u16;
       arena.right[0]=513u16; arena.count=2u16;
       match arena.left[511]==65535 && arena.right[0]==513 && arena.count==2 {true->42, _->7} }""", 42),
    ("bound-cast", """machine handle(index:u32)->u16 requires index < 512 { index as u16 }
       machine main()->u8 { match handle(511) == 511u16 {true->42, _->7} }""", 42),
    ("immutable-widen", """machine value(n:u13)->u64 { let copy:u16=n as u16; copy as u64 }
       machine main()->u8 { match value(8191u13) == 8191u64 {true->42, _->7} }""", 42),
]
REFUSALS = [
    ("wrong-carrier", "machine main()->u8 { let x:u13=42u16; 42 }", 1),
    ("unbounded-narrow", "machine handle(index:u32)->u16 {index as u16} machine main()->u8 {42}", 2),
    ("small-fold-overflow", "machine main()->u8 {let x:u2=3+1;42}", 1),
    ("const-overflow", "const X:u9=511+1; machine main()->u8 {42}", 1),
]
for width in (1, 2, 7, 9, 13, 16, 24, 31):
    limit=(1 << width)-1
    PROGRAMS.append((f"u{width}-boundary",
        f"machine f(x:u{width})->u{width} {{x}} machine main()->u8 {{match f({limit}u{width}) == {limit}u64 {{true -> 42, _ -> 7}}}}", 42))
    REFUSALS.append((f"u{width}-overflow",f"machine main()->u8 {{let x:u{width} = {limit+1}; 42}}",1))

if __name__ == "__main__":
    run_cases(__doc__, PROGRAMS, REFUSALS)
