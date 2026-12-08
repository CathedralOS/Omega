"""Propagate strict and inclusive bounds through the same unsigned entry operands."""
from compiler_cases import ROOT, encode, fixture_cases, run_cases
from directory_names import declaration


def const_line(source, prefix):
    start = source.index(prefix)
    end = source.index(b"\n", start) + 1
    return source[start:end]


def kernel_frame_copy():
    kernel = ROOT / "source/subsystems/compiler/math-kernel"
    source = (kernel / "whnf.omg").read_bytes()
    term_src = (kernel / "term.omg").read_bytes()
    start = source.index(b"    machine collect_rargs(")
    end = source.index(b"    machine do_focus(", start)
    entry = b"""machine main()->u8 terminates? {
    mutable terms: |tm|::TermArena;
    mutable scratch: WhnfScratch;
    mutable args: [u32;32];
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
    copy = (
        b"use term.omg as tm;\n"
        + const_line(source, b"public const WHNF_FRAME_CAP:")
        + declaration(source, b"public data WhnfScratch")
        + entry
        + source[start:end]
        + b"}"
    )
    term_decl = const_line(term_src, b"public const MAX_TERMS:") + declaration(term_src, b"public data TermArena")
    units = [(0, copy), (0, term_decl)]
    return encode([("kernel", 1)], [], units, 0, b"main", paths=["copy.omg", "term.omg"])[0]


def immutable_record_field_call_cases():
    header = b"data Pair [copy] { head: u32; argc: u32; }\nmachine make() -> Pair { Pair { head: 1, argc: 46 } }\nmachine sub_u(a: u32, b: u32) -> u32 requires a >= b { a - b }\n"
    pos = header + b"machine main() -> u8 { let p: Pair = make(); let np: u32 = 4; let d: u32 = match p.argc >= np { true -> sub_u(p.argc, np), _ -> 0 }; match d == 42 { true -> 42, _ -> 1 } }"
    neg_mut = header + b"machine main() -> u8 { mutable p: Pair = make(); let np: u32 = 4; let d: u32 = match p.argc >= np { true -> sub_u(p.argc, np), _ -> 0 }; match d == 42 { true -> 42, _ -> 1 } }"
    neg_borrow = header + b"machine helper(p: @mutable Pair, np: u32) -> u32 { match p.argc >= np { true -> sub_u(p.argc, np), _ -> 0 } }\nmachine main() -> u8 { mutable p: Pair = make(); let d: u32 = helper(@mutable p, 4); match d == 42 { true -> 42, _ -> 1 } }"
    pos_pkt = encode([("app", 1)], [], [(0, pos)], 0, b"main", paths=["main.omg"])[0]
    neg_mut_pkt, _, _, neg_mut_rows = encode([("app", 1)], [], [(0, neg_mut)], 0, b"main", paths=["main.omg"])
    neg_bor_pkt, _, _, neg_bor_rows = encode([("app", 1)], [], [(0, neg_borrow)], 0, b"main", paths=["main.omg"])
    return (
        ("immutable-record-field-call-guard", pos_pkt, 42),
        [
            ("mutable-record-field-call-guard", neg_mut_pkt, (2, neg_mut_rows[0][1] + neg_mut.index(b"sub_u(p.argc"))),
            ("borrowed-record-field-call-guard", neg_bor_pkt, (2, neg_bor_rows[0][1] + neg_borrow.index(b"sub_u(p.argc"))),
        ],
    )


if __name__ == "__main__":
    programs, refusals = fixture_cases(ROOT / "tests/fixtures/bootstrap/compiler_cases/transitive_orders")
    programs.insert(0, ("kernel-frame-copy", kernel_frame_copy(), 42))
    pos_case, neg_cases = immutable_record_field_call_cases()
    programs.append(pos_case)
    refusals.extend(neg_cases)
    run_cases(__doc__, programs, refusals)
