"""Propagate strict and inclusive bounds through the same unsigned entry operands."""
from compiler_cases import ROOT, encode, fixture_cases, run_cases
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


if __name__ == "__main__":
    programs, refusals = fixture_cases(ROOT / "tests/fixtures/bootstrap/compiler_cases/transitive_orders")
    programs.insert(0, ("kernel-frame-copy", kernel_frame_copy(), 42))
    run_cases(__doc__, programs, refusals)
