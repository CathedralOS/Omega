"""Propagate strict and inclusive bounds through the same unsigned entry operands."""
from compiler_cases import ROOT, encode, run_cases
from directory_names import declaration


def kernel_frame_copy():
    kernel = ROOT / "source/subsystems/compiler/math-kernel"
    source = (kernel / "whnf.omg").read_bytes()
    start = source.index(b"    machine collect_rargs(")
    end = source.index(b"    machine do_focus(", start)
    entry = b"""machine main()->u8 terminates? {
    let mutable terms: |tm|::TermArena;
    let mutable scratch: WhnfScratch;
    let mutable args: [u32;32];
    scratch.parent[2]=12;scratch.parent[1]=8;
    terms.c1[12]=81;terms.c1[8]=19;
    copy(@terms,@scratch,3,2,@mutable args);
    match args[0]==81 && args[1]==19 && args[2]==0 {true->42,_->7}
}
machine copy(ta:@|tm|::TermArena,ws:@WhnfScratch,fp:u32,needed:u32,dst:@mutable [u32;32])
requires fp<=256, needed<=32, fp>=needed terminates? {
    transition true {true->collect_rargs(ta,ws,fp,0,needed,dst)}
    machine done() terminates? {}
"""
    copy = b"use term.omg as tm;" + declaration(source, b"public data WhnfScratch") + entry + source[start:end] + b"}"
    units = [(0, copy), (0, (kernel / "term.omg").read_bytes()), (0, (kernel / "levels.omg").read_bytes())]
    return encode([("kernel", 1)], [], units, 0, b"main", paths=["copy.omg", "term.omg", "levels.omg"])[0]


def reverse(constraints, index="(fp-1)-i", prepare=""):
    return (f"machine copy(i:u32,needed:u32,fp:u32,other:u32)->u32 requires {constraints}"
            f"{{{prepare}{index}}}"
            "machine main()->u8{match copy(1,2,4,2)==2{true->42,_->7}}")


def forward(constraints, requirement):
    return (f"machine sink(i:u32,fp:u32)->u8 requires {requirement}{{42}}"
            f"machine pass(i:u32,needed:u32,fp:u32,other:u32)->u8 requires {constraints}"
            "{sink(i,fp)} machine main()->u8{pass(1,2,4,2)}")


def read_slice(relation):
    return (f"machine read(bytes:@[u8],i:u64,mid:u64)->u8 requires i{relation}mid,mid<=bytes.length"
            "{bytes[i]} machine main()->u8{let b:[u8;3]=[0,42,4];read(@b[..],1,2)}")


programs = [
    ("kernel-frame-copy", kernel_frame_copy(), 42),
    ("strict-slice-read", read_slice("<"), 42),
    ("strict-then-inclusive", reverse("i<needed,needed<=fp"), 42),
    ("inclusive-then-strict", reverse("needed<fp,i<=needed"), 42),
    ("reflexive-cycle", forward("i<=needed,needed<=other,other<=needed,other<=fp", "i<=fp"), 42),
    ("longer-strict-route", forward("i<=needed,needed<=fp,i<other,other<=needed", "i<fp"), 42),
]
refusals = [
    ("inclusive-slice-read", read_slice("<="), 2),
    ("cycle-has-no-strict-step", forward("i<=needed,needed<=other,other<=needed,other<=fp", "i<fp"), 2),
    ("disconnected", reverse("i<needed,other<=fp"), 2),
    ("inverted-link", reverse("i<needed,fp<=needed"), 2),
    ("extra-decrement", reverse("i<needed,needed<=fp", "((fp-1)-i)-1"), 2),
    ("reassigned-upper", reverse("i<needed,needed<=fp", "(local-1)-i", "let mutable local:u32=fp;local=0;"), 2),
    ("unrelated-projection", "data Bounds {n:u32;m:u32;} machine pick(t:@Bounds,i:u32,k:u32)->u32 "
                             "requires i<k,k<=t.n{t.m-1} machine main()->u8{42}", 2),
]

if __name__ == "__main__":
    run_cases(__doc__, programs, refusals)
