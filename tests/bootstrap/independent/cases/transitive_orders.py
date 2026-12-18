"""Propagate strict and inclusive bounds through the same unsigned entry operands."""
from compiler_cases import ROOT, encode, fixture_cases, run_cases
from directory_names import declaration


def const_line(source, prefix):
    start = source.index(prefix)
    end = source.index(b"\n", start) + 1
    return source[start:end]


def kernel_frame_copy():
    kernel = ROOT / "tests/fixtures/bootstrap/kernel_terms/kernel"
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
    machine done() {}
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
    neg_mut = header + b"machine main() -> u8 { mutable p: Pair = make(); let np: u32 = 4; let d: u32 = match p.argc >= np { true -> { p.argc = 0; sub_u(p.argc, np) }, _ -> 0 }; match d == 42 { true -> 42, _ -> 1 } }"
    neg_borrow = header + b"machine helper(p: @mutable Pair, np: u32) -> u32 { match p.argc >= np { true -> { p.argc = 0; sub_u(p.argc, np) }, _ -> 0 } }\nmachine main() -> u8 { mutable p: Pair = make(); let d: u32 = helper(@mutable p, 4); match d == 42 { true -> 42, _ -> 1 } }"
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


def transitive_guard_and_nested_match_cases():
    # 1. Transitive ceiling from `body < source.length && source.length < 1024`
    #    discharges `body as u32` and strict `<` at `u8` ceiling (256), while
    #    refusing disjunction `||`, inclusive `<= 256` into `u8`, and split
    #    guards with a mutated intermediate limit.
    pos_cast = (
        b"machine verdict(source: @[u8], type_length: u32) -> u8 {\n"
        b"    let body: u64 = 3 + (type_length as u64);\n"
        b"    transition body < source.length && source.length < 1024 {\n"
        b"        true -> {\n"
        b"            let a: u32 = body as u32;\n"
        b"            let b: u32 = (source.length - body) as u32;\n"
        b"            match a == 5 && b == 5 { true -> 42, _ -> 7 }\n"
        b"        },\n"
        b"        _ -> 7\n"
        b"    }\n"
        b"}\n"
        b"machine main() -> u8 { let s: [u8; 10] = [0,1,2,3,4,5,6,7,8,9]; verdict(@s[..], 2) }\n"
    )
    neg_disj = (
        b"machine verdict(source: @[u8], type_length: u32) -> u8 {\n"
        b"    let body: u64 = 3 + (type_length as u64);\n"
        b"    transition body < source.length || source.length < 1024 {\n"
        b"        true -> { let a: u32 = body as u32; match a == 5 { true -> 42, _ -> 7 } },\n"
        b"        _ -> 7\n"
        b"    }\n"
        b"}\n"
        b"machine main() -> u8 { let s: [u8; 10] = [0,1,2,3,4,5,6,7,8,9]; verdict(@s[..], 2) }\n"
    )
    neg_incl = (
        b"machine verdict(source: @[u8], type_length: u32) -> u8 {\n"
        b"    let body: u64 = 3 + (type_length as u64);\n"
        b"    transition body <= source.length && source.length <= 256 {\n"
        b"        true -> body as u8,\n"
        b"        _ -> 7\n"
        b"    }\n"
        b"}\n"
        b"machine main() -> u8 { let s: [u8; 10] = [0,1,2,3,4,5,6,7,8,9]; verdict(@s[..], 2) }\n"
    )
    neg_split = (
        b"machine verdict(x: u64) -> u8 {\n"
        b"    mutable lim: u64 = 5000000000;\n"
        b"    transition x < lim {\n"
        b"        true -> {\n"
        b"            lim = 5;\n"
        b"            transition lim < 1024 {\n"
        b"                true -> { let a: u32 = x as u32; match a == 1 { true -> 42, _ -> 7 } },\n"
        b"                _ -> 7\n"
        b"            }\n"
        b"        },\n"
        b"        _ -> 7\n"
        b"    }\n"
        b"}\n"
        b"machine main() -> u8 { verdict(1) }\n"
    )
    # 2. Mixed volatile + stable conjunction in a transition block retains the
    #    stable conjunct (`i < 128`) across impure expressions and nested
    #    `match`, while expiring the volatile conjunct (`i < env.count`) across
    #    a mutating call on `env`.
    pos_conj = (
        b"data Env { count: u64; vals: [u64; 128]; }\n"
        b"machine helper(x: u64) -> bool { x == 1 }\n"
        b"machine find(env: @Env, i: u64) -> u64 terminates? {\n"
        b"    transition i < env.count && i < 128 {\n"
        b"        true -> {\n"
        b"            let v: u64 = env.vals[i];\n"
        b"            let ok: bool = v == 9;\n"
        b"            match ok || helper(v) {\n"
        b"                true -> i,\n"
        b"                false -> find(env, i + 1)\n"
        b"            }\n"
        b"        },\n"
        b"        false -> 128\n"
        b"    }\n"
        b"}\n"
        b"machine main() -> u8 terminates? { mutable e: Env; e.count = 3; e.vals[2] = 1; match find(@e, 0) == 2 { true -> 42, _ -> 7 } }\n"
    )
    neg_vol = (
        b"data Env { count: u64; }\n"
        b"machine shrink(env: @mutable Env) { env.count = 0; }\n"
        b"machine bad(env: @mutable Env, i: u64) -> u64 {\n"
        b"    transition i < env.count && i < 128 {\n"
        b"        true -> {\n"
        b"            shrink(env);\n"
        b"            env.count - i\n"
        b"        },\n"
        b"        false -> 0\n"
        b"    }\n"
        b"}\n"
        b"machine main() -> u8 { mutable e: Env; e.count = 10; match bad(@mutable e, 3) == 7 { true -> 42, _ -> 7 } }\n"
    )
    # 3. Unsigned `!= 0` establishes `>= 1`, and a direct call arm with pure
    #    arguments keeps a volatile guard while checking its arguments, while
    #    signed `!= 0` and calls with impure arguments are refused.
    pos_ne0 = (
        b"data Env { x: u32; }\n"
        b"machine take(v: u32) -> u32 { v }\n"
        b"machine f(env: @mutable Env) -> u32 {\n"
        b"    match env.x != 0 { true -> take(env.x - 1), false -> 0 }\n"
        b"}\n"
        b"machine main() -> u8 { mutable e: Env; e.x = 43; match f(@mutable e) == 42 { true -> 42, _ -> 7 } }\n"
    )
    neg_signed_ne0 = (
        b"machine f(x: i32) -> u32 {\n"
        b"    transition x != 0 { true -> x as u32, false -> 0 }\n"
        b"}\n"
        b"machine main() -> u8 { match f(42) == 42 { true -> 42, _ -> 7 } }\n"
    )
    neg_impure_arg = (
        b"data Env { x: u32; }\n"
        b"machine zero(env: @mutable Env) -> u32 { env.x = 0; 0 }\n"
        b"machine take(a: u32, b: u32) -> u32 { a }\n"
        b"machine bad(env: @mutable Env) -> u32 {\n"
        b"    match env.x != 0 { true -> take(zero(env), env.x - 1), false -> 0 }\n"
        b"}\n"
        b"machine main() -> u8 { mutable e: Env; e.x = 43; match bad(@mutable e) == 0 { true -> 42, _ -> 7 } }\n"
    )
    # 4. Immutable locals declared inside a guarded arm retain that arm's
    #    guard when replayed for bounds, while locals declared before a later
    #    guard on a mutated scalar are refused. Immutable slice `.length`
    #    entry contracts survive inside transition blocks.
    pos_local_guard = (
        b"data Env { bind_depth: u32; parameter_domains: [u32; 16]; }\n"
        b"machine f(env: @Env, c0: u32) -> u32 {\n"
        b"    transition {\n"
        b"        c0 < env.bind_depth && env.bind_depth <= 16 -> {\n"
        b"            let slot: u64 = ((env.bind_depth - 1) - c0) as u64;\n"
        b"            env.parameter_domains[slot]\n"
        b"        },\n"
        b"        _ -> 0\n"
        b"    }\n"
        b"}\n"
        b"machine main() -> u8 { mutable e: Env; e.bind_depth = 3; e.parameter_domains[1] = 42; match f(@e, 1) == 42 { true -> 42, _ -> 7 } }\n"
    )
    neg_stale_local = (
        b"machine f() -> u8 {\n"
        b"    mutable arr: [u8; 16];\n"
        b"    mutable d: u32 = 20;\n"
        b"    let a: u32 = d - 1;\n"
        b"    d = 5;\n"
        b"    transition d <= 16 { true -> arr[a as u64], _ -> 7 }\n"
        b"}\n"
        b"machine main() -> u8 { f() }\n"
    )
    pos_slice_block = (
        b"machine f(parameters: @[u8], i: u64) -> u64 requires i < parameters.length {\n"
        b"    transition true { true -> { let nxt: u64 = i + 1; nxt }, _ -> 0 }\n"
        b"}\n"
        b"machine main() -> u8 { let p: [u8; 2] = [1, 2]; match f(@p[..], 0) == 1 { true -> 42, _ -> 7 } }\n"
    )
    pos_cast_pkt = encode([("app", 1)], [], [(0, pos_cast)], 0, b"main", paths=["main.omg"])[0]
    pos_conj_pkt = encode([("app", 1)], [], [(0, pos_conj)], 0, b"main", paths=["main.omg"])[0]
    pos_ne0_pkt = encode([("app", 1)], [], [(0, pos_ne0)], 0, b"main", paths=["main.omg"])[0]
    pos_local_guard_pkt = encode([("app", 1)], [], [(0, pos_local_guard)], 0, b"main", paths=["main.omg"])[0]
    pos_slice_block_pkt = encode([("app", 1)], [], [(0, pos_slice_block)], 0, b"main", paths=["main.omg"])[0]
    neg_disj_pkt = encode([("app", 1)], [], [(0, neg_disj)], 0, b"main", paths=["main.omg"])[0]
    neg_incl_pkt = encode([("app", 1)], [], [(0, neg_incl)], 0, b"main", paths=["main.omg"])[0]
    neg_split_pkt = encode([("app", 1)], [], [(0, neg_split)], 0, b"main", paths=["main.omg"])[0]
    neg_vol_pkt = encode([("app", 1)], [], [(0, neg_vol)], 0, b"main", paths=["main.omg"])[0]
    neg_signed_ne0_pkt = encode([("app", 1)], [], [(0, neg_signed_ne0)], 0, b"main", paths=["main.omg"])[0]
    neg_impure_arg_pkt = encode([("app", 1)], [], [(0, neg_impure_arg)], 0, b"main", paths=["main.omg"])[0]
    neg_stale_local_pkt = encode([("app", 1)], [], [(0, neg_stale_local)], 0, b"main", paths=["main.omg"])[0]
    return (
        [
            ("transitive-slice-length-cast", pos_cast_pkt, 42),
            ("stable-conjunct-nested-match", pos_conj_pkt, 42),
            ("unsigned-nonzero-and-guarded-call", pos_ne0_pkt, 42),
            ("guarded-local-initializer-index", pos_local_guard_pkt, 42),
            ("slice-length-requires-in-transition-block", pos_slice_block_pkt, 42),
        ],
        [
            ("transitive-slice-length-disjunction", neg_disj_pkt, 2),
            ("transitive-inclusive-boundary-cast", neg_incl_pkt, 2),
            ("transitive-mutable-intermediate-split", neg_split_pkt, 2),
            ("volatile-conjunct-dropped-after-call", neg_vol_pkt, 2),
            ("signed-nonzero-cast-refused", neg_signed_ne0_pkt, 2),
            ("impure-call-arg-drops-volatile-guard", neg_impure_arg_pkt, 2),
            ("stale-local-before-guard-refused", neg_stale_local_pkt, 2),
        ],
    )


def mixed_boolean_local_guard_cases():
    # 5. Immutable boolean locals initialized from mixed mutable/immutable
    #    predicates retain their pure stable conjuncts across calls and
    #    mutations while refusing volatile conjuncts, mutable flags, and
    #    disjunctions.
    pos_mixed_call = (
        b"data Graph { limit: u64; slots: [u8; 4]; }\n"
        b"machine add(g: @mutable Graph, idx: u64) -> u8 {\n"
        b"    let valid: bool = g.limit > 0 && idx < 4;\n"
        b"    transition valid { true -> write_slot(g, idx), _ -> 7 }\n"
        b"    machine write_slot(g: @mutable Graph, idx: u64) -> u8 requires idx < 4 {\n"
        b"        g.slots[idx] = 42;\n"
        b"        g.slots[idx]\n"
        b"    }\n"
        b"}\n"
        b"machine main() -> u8 { mutable g: Graph; g.limit = 1; add(@mutable g, 2) }\n"
    )
    pos_mixed_block = (
        b"data Graph { limit: u64; slots: [u8; 4]; }\n"
        b"machine read_after_write(g: @mutable Graph, idx: u64) -> u8 {\n"
        b"    let valid: bool = g.limit > 0 && idx < 4;\n"
        b"    transition valid {\n"
        b"        true -> { g.limit = 0; g.slots[idx] },\n"
        b"        _ -> 7\n"
        b"    }\n"
        b"}\n"
        b"machine main() -> u8 { mutable g: Graph; g.limit = 1; g.slots[3] = 42; read_after_write(@mutable g, 3) }\n"
    )
    pos_false_disj = (
        b"data Graph { limit: u64; slots: [u8; 4]; }\n"
        b"machine check_neg(g: @mutable Graph, idx: u64) -> u8 {\n"
        b"    let bad: bool = g.limit == 0 || idx >= 4;\n"
        b"    transition bad { true -> 7, _ -> pick(g, idx) }\n"
        b"    machine pick(g: @mutable Graph, idx: u64) -> u8 requires idx < 4 { g.slots[idx] }\n"
        b"}\n"
        b"machine main() -> u8 { mutable g: Graph; g.limit = 1; g.slots[1] = 42; check_neg(@mutable g, 1) }\n"
    )
    neg_volatile = (
        b"data Graph { limit: u64; }\n"
        b"machine bad(g: @mutable Graph, idx: u64) -> u64 {\n"
        b"    let valid: bool = g.limit > 0 && idx < 4;\n"
        b"    g.limit = 0;\n"
        b"    transition valid { true -> g.limit - 1, _ -> 0 }\n"
        b"}\n"
        b"machine main() -> u8 { mutable g: Graph; g.limit = 2; match bad(@mutable g, 1) == 0 { true -> 42, _ -> 7 } }\n"
    )
    neg_mut_flag = (
        b"data Graph { limit: u64; slots: [u8; 4]; }\n"
        b"machine bad(g: @mutable Graph, idx: u64) -> u8 {\n"
        b"    mutable valid: bool = g.limit > 0 && idx < 4;\n"
        b"    transition valid { true -> pick(g, idx), _ -> 7 }\n"
        b"    machine pick(g: @mutable Graph, idx: u64) -> u8 requires idx < 4 { g.slots[idx] }\n"
        b"}\n"
        b"machine main() -> u8 { mutable g: Graph; g.limit = 1; bad(@mutable g, 1) }\n"
    )
    neg_disj = (
        b"data Graph { limit: u64; slots: [u8; 4]; }\n"
        b"machine bad(g: @mutable Graph, idx: u64) -> u8 {\n"
        b"    let valid: bool = g.limit > 0 || idx < 4;\n"
        b"    transition valid { true -> pick(g, idx), _ -> 7 }\n"
        b"    machine pick(g: @mutable Graph, idx: u64) -> u8 requires idx < 4 { g.slots[idx] }\n"
        b"}\n"
        b"machine main() -> u8 { mutable g: Graph; g.limit = 1; bad(@mutable g, 1) }\n"
    )
    return (
        [
            ("mixed-bool-local-call-guard", encode([("app", 1)], [], [(0, pos_mixed_call)], 0, b"main", paths=["main.omg"])[0], 42),
            ("mixed-bool-local-block-mutation-guard", encode([("app", 1)], [], [(0, pos_mixed_block)], 0, b"main", paths=["main.omg"])[0], 42),
            ("mixed-bool-local-false-disjunction", encode([("app", 1)], [], [(0, pos_false_disj)], 0, b"main", paths=["main.omg"])[0], 42),
        ],
        [
            ("mixed-bool-local-volatile-conjunct-refused", encode([("app", 1)], [], [(0, neg_volatile)], 0, b"main", paths=["main.omg"])[0], 2),
            ("mixed-bool-local-mutable-flag-refused", encode([("app", 1)], [], [(0, neg_mut_flag)], 0, b"main", paths=["main.omg"])[0], 2),
            ("mixed-bool-local-disjunction-refused", encode([("app", 1)], [], [(0, neg_disj)], 0, b"main", paths=["main.omg"])[0], 2),
        ],
    )


def slice_length_order_cases():
    # 6. Slice-length entry orders (`a.length <= b.length`, `<`, `==`) check
    #    both forwarded and known-length slice arguments and compose
    #    transitively with index and strict positivity proofs.
    pos_starts_with = (
        b"machine starts_with(s: @[u8], pref: @[u8]) -> bool terminates? {\n"
        b"    transition pref.length <= s.length { true -> walk(s, pref, 0), _ -> false }\n"
        b"    machine walk(s: @[u8], pref: @[u8], i: u64) -> bool requires pref.length <= s.length terminates? {\n"
        b"        transition i < pref.length { true -> step(s, pref, i), _ -> true }\n"
        b"    }\n"
        b"    machine step(s: @[u8], pref: @[u8], i: u64) -> bool requires pref.length <= s.length, i < pref.length terminates? {\n"
        b"        transition s[i] == pref[i] { true -> walk(s, pref, i + 1), _ -> false }\n"
        b"    }\n"
        b"}\n"
        b'machine main() -> u8 terminates? {\n'
        b'    let a: bool = starts_with("https://cathedral", "https://");\n'
        b'    let b: bool = starts_with("http://x", "https://");\n'
        b'    let c: bool = starts_with("hi", "hello");\n'
        b"    match a && !b && !c { true -> 42, _ -> 7 }\n"
        b"}\n"
    )
    pos_strict = (
        b"machine first_and_at(a: @[u8], b: @[u8], i: u64) -> u8 requires a.length < b.length, i < a.length {\n"
        b"    let head: u8 = b[0];\n"
        b"    let elem: u8 = b[i];\n"
        b"    match head == 10 && elem == 20 { true -> 42, _ -> 7 }\n"
        b"}\n"
        b"machine main() -> u8 {\n"
        b"    let short: [u8; 2] = [1, 2];\n"
        b"    let long: [u8; 4] = [10, 20, 30, 40];\n"
        b"    first_and_at(@short[..], @long[..], 1)\n"
        b"}\n"
    )
    pos_equal = (
        b"machine check_pair(a: @[u8], b: @[u8], i: u64) -> u8 requires a.length == b.length, i < b.length {\n"
        b"    match a[i] == b[i] { true -> 42, _ -> 7 }\n"
        b"}\n"
        b"machine forward_eq(x: @[u8], y: @[u8], i: u64) -> u8 {\n"
        b"    transition x.length == y.length && i < y.length { true -> check_pair(x, y, i), _ -> 7 }\n"
        b"}\n"
        b"machine main() -> u8 {\n"
        b"    let p: [u8; 3] = [5, 9, 11];\n"
        b"    let q: [u8; 3] = [1, 9, 2];\n"
        b"    forward_eq(@p[..], @q[..], 1)\n"
        b"}\n"
    )
    pos_known_forwarded = (
        b"machine need_le(a: @[u8], b: @[u8]) -> u8 requires a.length <= b.length { 42 }\n"
        b"machine check_both(s: @[u8]) -> u8 {\n"
        b'    transition s.length >= 3 && s.length <= 4 {\n'
        b'        true -> match need_le("abc", s) == 42 && need_le(s, "abcd") == 42 { true -> 42, _ -> 7 },\n'
        b"        _ -> 7\n"
        b"    }\n"
        b"}\n"
        b'machine main() -> u8 { check_both("xyz") }\n'
    )
    neg_unguarded = (
        b"machine need_le(a: @[u8], b: @[u8]) -> u8 requires a.length <= b.length { 42 }\n"
        b"machine bad(s: @[u8], pref: @[u8]) -> u8 { need_le(pref, s) }\n"
        b'machine main() -> u8 { bad("abcd", "ab") }\n'
    )
    neg_strict_from_incl = (
        b"machine need_lt(a: @[u8], b: @[u8]) -> u8 requires a.length < b.length { b[0] }\n"
        b"machine bad(a: @[u8], b: @[u8]) -> u8 {\n"
        b"    transition a.length <= b.length { true -> need_lt(a, b), _ -> 7 }\n"
        b"}\n"
        b'machine main() -> u8 { bad("a", "ab") }\n'
    )
    neg_reversed = (
        b"machine bad(s: @[u8], pref: @[u8], i: u64) -> u8 requires s.length <= pref.length, i < pref.length {\n"
        b"    s[i]\n"
        b"}\n"
        b'machine main() -> u8 { bad("abcd", "abcd", 0) }\n'
    )
    neg_incl_index = (
        b"machine bad(s: @[u8], pref: @[u8], i: u64) -> u8 requires pref.length <= s.length, i <= pref.length {\n"
        b"    s[i]\n"
        b"}\n"
        b'machine main() -> u8 { bad("abcd", "ab", 0) }\n'
    )
    neg_eq_from_le = (
        b"machine need_eq(a: @[u8], b: @[u8]) -> u8 requires a.length == b.length { 42 }\n"
        b"machine bad(a: @[u8], b: @[u8]) -> u8 {\n"
        b"    transition a.length <= b.length { true -> need_eq(a, b), _ -> 7 }\n"
        b"}\n"
        b'machine main() -> u8 { bad("ab", "ab") }\n'
    )
    return (
        [
            ("slice-length-starts-with-transitive", encode([("app", 1)], [], [(0, pos_starts_with)], 0, b"main", paths=["main.omg"])[0], 42),
            ("slice-length-strict-positive", encode([("app", 1)], [], [(0, pos_strict)], 0, b"main", paths=["main.omg"])[0], 42),
            ("slice-length-equal-symmetric", encode([("app", 1)], [], [(0, pos_equal)], 0, b"main", paths=["main.omg"])[0], 42),
            ("slice-length-known-vs-forwarded", encode([("app", 1)], [], [(0, pos_known_forwarded)], 0, b"main", paths=["main.omg"])[0], 42),
        ],
        [
            ("slice-length-order-unguarded-refused", encode([("app", 1)], [], [(0, neg_unguarded)], 0, b"main", paths=["main.omg"])[0], 2),
            ("slice-length-inclusive-cannot-prove-strict", encode([("app", 1)], [], [(0, neg_strict_from_incl)], 0, b"main", paths=["main.omg"])[0], 2),
            ("slice-length-reversed-order-refused", encode([("app", 1)], [], [(0, neg_reversed)], 0, b"main", paths=["main.omg"])[0], 2),
            ("slice-length-inclusive-index-refused", encode([("app", 1)], [], [(0, neg_incl_index)], 0, b"main", paths=["main.omg"])[0], 2),
            ("slice-length-equal-from-inclusive-refused", encode([("app", 1)], [], [(0, neg_eq_from_le)], 0, b"main", paths=["main.omg"])[0], 2),
        ],
    )


def slice_length_extent_cases():
    # 7. Slice-length addends in slice-extent bounds (`suf.length <= s.length - base`,
    #    `i <= buf.length - needle.length`), exact subtraction cancellation
    #    (`s.length - suf.length`), `SliceExtent` successor bounds (`needle.length > 0`),
    #    and offset slice reads (`s[base + i]`).
    pos_ends_with_ci = (
        b"machine to_lower(c: u8) -> u8 { transition c >= 65 && c <= 90 { true -> ((c as u64) + 32) as u8, _ -> c } }\n"
        b"machine ends_with_ci(s: @[u8], suf: @[u8]) -> bool terminates? {\n"
        b"    transition suf.length <= s.length { true -> walk(s, suf, s.length - suf.length, 0), _ -> false }\n"
        b"    machine walk(s: @[u8], suf: @[u8], base: u64, i: u64) -> bool\n"
        b"    requires base <= s.length, suf.length <= s.length - base terminates? {\n"
        b"        transition i < suf.length { true -> step(s, suf, base, i), _ -> true }\n"
        b"    }\n"
        b"    machine step(s: @[u8], suf: @[u8], base: u64, i: u64) -> bool\n"
        b"    requires base <= s.length, suf.length <= s.length - base, i < suf.length terminates? {\n"
        b"        transition to_lower(s[base + i]) == to_lower(suf[i]) { true -> walk(s, suf, base, i + 1), _ -> false }\n"
        b"    }\n"
        b"}\n"
        b'machine main() -> u8 terminates? {\n'
        b'    let a: bool = ends_with_ci("tool.BAT", ".bat");\n'
        b'    let b: bool = ends_with_ci("tool.exe", ".bat");\n'
        b'    let c: bool = ends_with_ci("ab", ".bat");\n'
        b"    match a && !b && !c { true -> 42, _ -> 7 }\n"
        b"}\n"
    )
    pos_contains_substr = (
        b"machine has_prefix_at(buf: @[u8], pos: u64, lit: @[u8]) -> bool terminates? {\n"
        b"    transition pos <= buf.length && lit.length <= buf.length - pos { true -> walk(buf, pos, lit, 0), _ -> false }\n"
        b"    machine walk(buf: @[u8], pos: u64, lit: @[u8], i: u64) -> bool\n"
        b"    requires pos <= buf.length, lit.length <= buf.length - pos terminates? {\n"
        b"        transition i < lit.length { true -> step(buf, pos, lit, i), _ -> true }\n"
        b"    }\n"
        b"    machine step(buf: @[u8], pos: u64, lit: @[u8], i: u64) -> bool\n"
        b"    requires pos <= buf.length, lit.length <= buf.length - pos, i < lit.length terminates? {\n"
        b"        transition buf[pos + i] == lit[i] { true -> walk(buf, pos, lit, i + 1), _ -> false }\n"
        b"    }\n"
        b"}\n"
        b"machine contains_substr(buf: @[u8], needle: @[u8]) -> bool terminates? {\n"
        b"    transition needle.length > 0 && needle.length <= buf.length { true -> walk(buf, needle, 0), _ -> false }\n"
        b"    machine walk(buf: @[u8], needle: @[u8], i: u64) -> bool\n"
        b"    requires needle.length > 0, needle.length <= buf.length terminates? {\n"
        b"        transition i <= buf.length - needle.length { true -> step(buf, needle, i), _ -> false }\n"
        b"    }\n"
        b"    machine step(buf: @[u8], needle: @[u8], i: u64) -> bool\n"
        b"    requires needle.length > 0, needle.length <= buf.length, i <= buf.length - needle.length terminates? {\n"
        b"        transition has_prefix_at(buf, i, needle) { true -> true, _ -> walk(buf, needle, i + 1) }\n"
        b"    }\n"
        b"}\n"
        b'machine main() -> u8 terminates? {\n'
        b'    let a: bool = contains_substr("version = 4; assumed_binding", "assumed_binding");\n'
        b'    let b: bool = contains_substr("version = 4", "assumed_binding");\n'
        b'    let c: bool = contains_substr("abc", "xyz");\n'
        b"    match a && !b && !c { true -> 42, _ -> 7 }\n"
        b"}\n"
    )
    pos_known_sub = (
        b"machine last_eq(s: @[u8], suf: @[u8], base: u64, i: u64) -> u8\n"
        b"requires base <= s.length, suf.length <= s.length - base, i < suf.length {\n"
        b"    match s[base + i] == suf[i] { true -> 42, _ -> 7 }\n"
        b"}\n"
        b"machine check(s: @[u8]) -> u8 {\n"
        b'    transition s.length >= 3 { true -> last_eq(s, "abc", s.length - 3, 2), _ -> 7 }\n'
        b"}\n"
        b'machine main() -> u8 { check("xxabc") }\n'
    )
    neg_incl_index = (
        b"machine bad(s: @[u8], suf: @[u8], base: u64, i: u64) -> u8\n"
        b"requires base <= s.length, suf.length <= s.length - base, i <= suf.length {\n"
        b"    s[base + i]\n"
        b"}\n"
        b'machine main() -> u8 { bad("abcd", "cd", 2, 0) }\n'
    )
    neg_wrong_slice = (
        b"machine bad(s: @[u8], other: @[u8], suf: @[u8], base: u64, i: u64) -> u8\n"
        b"requires base <= s.length, suf.length <= other.length - base, i < suf.length {\n"
        b"    s[base + i]\n"
        b"}\n"
        b'machine main() -> u8 { bad("abcd", "abcd", "cd", 2, 0) }\n'
    )
    neg_cancel_strict = (
        b"machine need_lt(s: @[u8], suf: @[u8], base: u64) -> u8\n"
        b"requires base <= s.length, suf.length < s.length - base { 42 }\n"
        b"machine bad(s: @[u8], suf: @[u8]) -> u8 {\n"
        b"    transition suf.length <= s.length { true -> need_lt(s, suf, s.length - suf.length), _ -> 7 }\n"
        b"}\n"
        b'machine main() -> u8 { bad("abcd", "cd") }\n'
    )
    neg_cancel_unproved = (
        b"machine need_le(s: @[u8], suf: @[u8], base: u64) -> u8\n"
        b"requires base <= s.length, suf.length <= s.length - base { 42 }\n"
        b"machine bad(s: @[u8], suf: @[u8]) -> u8 {\n"
        b"    transition s.length >= 1 { true -> need_le(s, suf, s.length - 1), _ -> 7 }\n"
        b"}\n"
        b'machine main() -> u8 { bad("abcd", "cd") }\n'
    )
    neg_succ_zero = (
        b"machine bad(buf: @[u8], needle: @[u8], i: u64) -> u64\n"
        b"requires needle.length <= buf.length, i <= buf.length - needle.length {\n"
        b"    i + 1\n"
        b"}\n"
        b'machine main() -> u8 { match bad("abcd", "ab", 0) == 1 { true -> 42, _ -> 7 } }\n'
    )
    neg_sub_unguarded = (
        b"machine bad(buf: @[u8], needle: @[u8]) -> u64 { buf.length - needle.length }\n"
        b'machine main() -> u8 { match bad("abcd", "ab") == 2 { true -> 42, _ -> 7 } }\n'
    )
    return (
        [
            ("slice-extent-ends-with-ci", encode([("app", 1)], [], [(0, pos_ends_with_ci)], 0, b"main", paths=["main.omg"])[0], 42),
            ("slice-extent-has-prefix-and-contains-substr", encode([("app", 1)], [], [(0, pos_contains_substr)], 0, b"main", paths=["main.omg"])[0], 42),
            ("slice-extent-known-slice-subtraction", encode([("app", 1)], [], [(0, pos_known_sub)], 0, b"main", paths=["main.omg"])[0], 42),
        ],
        [
            ("slice-extent-inclusive-index-refused", encode([("app", 1)], [], [(0, neg_incl_index)], 0, b"main", paths=["main.omg"])[0], 2),
            ("slice-extent-wrong-slice-refused", encode([("app", 1)], [], [(0, neg_wrong_slice)], 0, b"main", paths=["main.omg"])[0], 2),
            ("slice-extent-cancel-strict-refused", encode([("app", 1)], [], [(0, neg_cancel_strict)], 0, b"main", paths=["main.omg"])[0], 2),
            ("slice-extent-cancel-unproved-subtrahend-refused", encode([("app", 1)], [], [(0, neg_cancel_unproved)], 0, b"main", paths=["main.omg"])[0], 2),
            ("slice-extent-successor-without-positive-refused", encode([("app", 1)], [], [(0, neg_succ_zero)], 0, b"main", paths=["main.omg"])[0], 2),
            ("slice-extent-subtraction-without-order-refused", encode([("app", 1)], [], [(0, neg_sub_unguarded)], 0, b"main", paths=["main.omg"])[0], 2),
        ],
    )


def quoted_bytes_array_and_literal_eq_cases():
    # 8. Quoted-bytes `[u8; N]` fixed-array initializers, exact subword unsigned
    #    literal addition (`c + 32` for `u8`), and exact slice-length literal
    #    entry contracts (`requires p.length == 10`) discharging `p[i]` for `i < 10`.
    pos_array_and_u8 = (
        b"machine to_lower(c: u8) -> u8 {\n"
        b"    transition c >= 65 && c <= 90 { true -> (c + 32), _ -> c }\n"
        b"}\n"
        b"machine add_edge(c: u8) -> u8 {\n"
        b"    transition c <= 223 { true -> c + 32, _ -> 0 }\n"
        b"}\n"
        b"machine check_eq(p: @[u8], w: @[u8], i: u64) -> bool\n"
        b"requires p.length == 10, w.length == 10 terminates? {\n"
        b"    transition i < 10 { true -> step(p, w, i), _ -> true }\n"
        b"    machine step(p: @[u8], w: @[u8], i: u64) -> bool\n"
        b"    requires p.length == 10, w.length == 10, i < 10 terminates? {\n"
        b"        transition to_lower(p[i]) == w[i] { true -> check_eq(p, w, i + 1), _ -> false }\n"
        b"    }\n"
        b"}\n"
        b"machine is_lock(s: @[u8]) -> bool terminates? {\n"
        b'    let want: [u8; 10] = "omega.lock";\n'
        b"    transition s.length == 10 { true -> check_eq(s, @want[..], 0), _ -> false }\n"
        b"}\n"
        b"machine main() -> u8 terminates? {\n"
        b'    let ext: [u8; 5] = "ext::";\n'
        b'    let ok1: bool = is_lock("OMEGA.LOCK");\n'
        b'    let ok2: bool = !is_lock("other.lock");\n'
        b'    let ok3: bool = !is_lock("short");\n'
        b"    let ok4: bool = ext[0] == 101 && ext[4] == 58 && add_edge(223) == 255;\n"
        b"    match ok1 && ok2 && ok3 && ok4 { true -> 42, _ -> 7 }\n"
        b"}\n"
    )
    neg_array_len = (
        b'machine main() -> u8 { let p: [u8; 4] = "abc"; p[0] }\n'
    )
    neg_array_elem = (
        b'machine main() -> u8 { let p: [u16; 3] = "abc"; match p[0] == 97 { true -> 42, _ -> 7 } }\n'
    )
    neg_u8_overflow = (
        b"machine bad(c: u8) -> u8 { transition c <= 224 { true -> c + 32, _ -> 0 } }\n"
        b"machine main() -> u8 { bad(100) }\n"
    )
    neg_len_eq_mismatch = (
        b"machine need_ten(p: @[u8]) -> u8 requires p.length == 10 { p[0] }\n"
        b'machine main() -> u8 { need_ten("short") }\n'
    )
    neg_len_eq_oob = (
        b"machine bad(p: @[u8], i: u64) -> u8 requires p.length == 10, i <= 10 { p[i] }\n"
        b'machine main() -> u8 { bad("0123456789", 0) }\n'
    )
    pos_fallthrough = (
        b"machine skip(p: @[u8]) -> bool { false }\n"
        b"machine first_byte(p: @[u8]) -> u8 requires p.length > 0 { p[0] }\n"
        b"machine check(p: @[u8], mode: u32) -> u8 {\n"
        b"    transition {\n"
        b"        mode == 1 -> 7,\n"
        b"        p.length == 0 -> 7,\n"
        b"        skip(p) -> 7,\n"
        b"        _ -> first_byte(p)\n"
        b"    }\n"
        b"}\n"
        b'machine main() -> u8 { match check("A", 0) == 65 { true -> 42, _ -> 7 } }\n'
    )
    neg_fallthrough_mut = (
        b"data Box { n: u64; }\n"
        b"machine zero(b: @mutable Box) -> bool { b.n = 0; false }\n"
        b"machine need_pos(v: u64) -> u8 requires v > 0 { 42 }\n"
        b"machine bad(b: @mutable Box) -> u8 {\n"
        b"    transition {\n"
        b"        b.n == 0 -> 7,\n"
        b"        zero(b) -> 7,\n"
        b"        _ -> need_pos(b.n)\n"
        b"    }\n"
        b"}\n"
        b"machine main() -> u8 { mutable b: Box; b.n = 1; bad(@mutable b) }\n"
    )
    return (
        [
            ("quoted-bytes-array-u8-add-and-len-eq", encode([("app", 1)], [], [(0, pos_array_and_u8)], 0, b"main", paths=["main.omg"])[0], 42),
            ("transition-fallthrough-transfer-guard", encode([("app", 1)], [], [(0, pos_fallthrough)], 0, b"main", paths=["main.omg"])[0], 42),
        ],
        [
            ("quoted-bytes-array-wrong-length-refused", encode([("app", 1)], [], [(0, neg_array_len)], 0, b"main", paths=["main.omg"])[0], 1),
            ("quoted-bytes-array-non-u8-refused", encode([("app", 1)], [], [(0, neg_array_elem)], 0, b"main", paths=["main.omg"])[0], 2),
            ("u8-literal-add-overflow-refused", encode([("app", 1)], [], [(0, neg_u8_overflow)], 0, b"main", paths=["main.omg"])[0], 2),
            ("slice-length-literal-eq-mismatch-refused", encode([("app", 1)], [], [(0, neg_len_eq_mismatch)], 0, b"main", paths=["main.omg"])[0], 2),
            ("slice-length-literal-eq-oob-index-refused", encode([("app", 1)], [], [(0, neg_len_eq_oob)], 0, b"main", paths=["main.omg"])[0], 2),
            ("transition-fallthrough-volatile-after-call-refused", encode([("app", 1)], [], [(0, neg_fallthrough_mut)], 0, b"main", paths=["main.omg"])[0], 2),
        ],
    )


def indexed_floor_and_discard_match_cases():
    # 9. Lower-bound guards on indexed reads (`indeg[t] > 0 -> indeg[t] - 1`,
    #    `!= 0`) and statement-position `match` expressions whose arms return
    #    Unit/Copy values (both in state bodies and inside transition blocks).
    pos_floor_and_match = (
        b"data Acc { total: u32; }\n"
        b"machine add(a: @mutable Acc, v: u32) requires v <= 100 {\n"
        b"    transition a.total <= 1000 { true -> { a.total = a.total + v; }, _ -> {} }\n"
        b"}\n"
        b"machine dec_slot(arr: @mutable [u8; 4], t: u64) requires t < 4 {\n"
        b"    arr[t] = match arr[t] > 0 { true -> arr[t] - 1, _ -> 0 };\n"
        b"}\n"
        b"machine apply(a: @mutable Acc, sel: u8) {\n"
        b"    match sel {\n"
        b"        0 -> add(a, 10),\n"
        b"        1 -> add(a, 20),\n"
        b"        _ -> add(a, 30)\n"
        b"    };\n"
        b"    transition sel < 2 {\n"
        b"        true -> {\n"
        b"            match sel {\n"
        b"                0 -> add(a, 1),\n"
        b"                _ -> add(a, 2)\n"
        b"            };\n"
        b"        },\n"
        b"        _ -> {}\n"
        b"    }\n"
        b"}\n"
        b"machine main() -> u8 {\n"
        b"    mutable arr: [u8; 4] = [0, 3, 1, 0];\n"
        b"    dec_slot(@mutable arr, 0);\n"
        b"    dec_slot(@mutable arr, 1);\n"
        b"    dec_slot(@mutable arr, 2);\n"
        b"    mutable a: Acc;\n"
        b"    apply(@mutable a, 0);\n"
        b"    apply(@mutable a, 1);\n"
        b"    apply(@mutable a, 5);\n"
        b"    match arr[0] == 0 && arr[1] == 2 && arr[2] == 0 && a.total == 63 { true -> 42, _ -> 7 }\n"
        b"}\n"
    )
    neg_floor_ge0 = (
        b"machine bad(arr: @mutable [u8; 4], t: u64) -> u8 requires t < 4 {\n"
        b"    match arr[t] >= 0 { true -> arr[t] - 1, _ -> 0 }\n"
        b"}\n"
        b"machine main() -> u8 { mutable a: [u8; 4] = [1, 0, 0, 0]; bad(@mutable a, 0) }\n"
    )
    neg_floor_other_idx = (
        b"machine bad(arr: @mutable [u8; 4], a: u64, b: u64) -> u8 requires a < 4, b < 4 {\n"
        b"    match arr[a] > 0 { true -> arr[b] - 1, _ -> 0 }\n"
        b"}\n"
        b"machine main() -> u8 { mutable x: [u8; 4] = [1, 1, 0, 0]; bad(@mutable x, 0, 1) }\n"
    )
    neg_floor_mutated = (
        b"machine bad(arr: @mutable [u8; 4], t: u64) -> u8 requires t < 4 {\n"
        b"    transition arr[t] > 0 { true -> { arr[t] = 0; arr[t] - 1 }, _ -> 0 }\n"
        b"}\n"
        b"machine main() -> u8 { mutable x: [u8; 4] = [2, 0, 0, 0]; bad(@mutable x, 0) }\n"
    )
    neg_discard_mismatch = (
        b"machine noop() {}\n"
        b"machine bad(sel: u8) -> u8 {\n"
        b"    match sel { 0 -> noop(), _ -> 5 };\n"
        b"    42\n"
        b"}\n"
        b"machine main() -> u8 { bad(0) }\n"
    )
    return (
        [
            ("indexed-floor-and-discard-match", encode([("app", 1)], [], [(0, pos_floor_and_match)], 0, b"main", paths=["main.omg"])[0], 42),
        ],
        [
            ("indexed-floor-inclusive-zero-refused", encode([("app", 1)], [], [(0, neg_floor_ge0)], 0, b"main", paths=["main.omg"])[0], 2),
            ("indexed-floor-different-index-refused", encode([("app", 1)], [], [(0, neg_floor_other_idx)], 0, b"main", paths=["main.omg"])[0], 2),
            ("indexed-floor-mutated-before-sub-refused", encode([("app", 1)], [], [(0, neg_floor_mutated)], 0, b"main", paths=["main.omg"])[0], 2),
            ("discard-match-arm-type-mismatch-refused", encode([("app", 1)], [], [(0, neg_discard_mismatch)], 0, b"main", paths=["main.omg"])[0], 1),
        ],
    )


def slice_sum_ceiling_and_scalar_upper_cases():
    pos_slice_sum = (
        b"machine append(dst: @mutable [u8; 16], pos: @mutable u64, s: @[u8]) terminates? {\n"
        b"    let base: u64 = $pos;\n"
        b"    transition base <= 16 && s.length <= 16 - base {\n"
        b"        true -> walk(dst, base, s, 0, pos),\n"
        b"        _ -> {}\n"
        b"    }\n"
        b"    machine walk(dst: @mutable [u8; 16], base: u64, s: @[u8], i: u64, pos: @mutable u64)\n"
        b"    requires base <= 16, s.length <= 16 - base terminates? {\n"
        b"        transition i < s.length {\n"
        b"            true -> step(dst, base, s, i, pos),\n"
        b"            _ -> { $pos = base + s.length; }\n"
        b"        }\n"
        b"    }\n"
        b"    machine step(dst: @mutable [u8; 16], base: u64, s: @[u8], i: u64, pos: @mutable u64)\n"
        b"    requires base <= 16, s.length <= 16 - base, i < s.length terminates? {\n"
        b"        dst[base + i] = s[i];\n"
        b"        transition { _ -> walk(dst, base, s, i + 1, pos) }\n"
        b"    }\n"
        b"}\n"
        b"machine main() -> u8 terminates? {\n"
        b"    mutable out: [u8; 16];\n"
        b"    mutable p: u64 = 0;\n"
        b"    append(@mutable out, @mutable p, \"ab\");\n"
        b"    append(@mutable out, @mutable p, \"cd\");\n"
        b"    match p == 4 && out[0] == 97 && out[3] == 100 { true -> 42, _ -> 7 }\n"
        b"}\n"
    )
    pos_slice_scalar_and_match = (
        b"machine match_at(buf: @[u8], lim: u64, pos: u64, lit: @[u8]) -> bool terminates? {\n"
        b"    transition lim <= buf.length && pos <= lim && lit.length <= lim - pos && lit.length <= buf.length - pos {\n"
        b"        true -> walk(buf, pos, lit, 0),\n"
        b"        _ -> false\n"
        b"    }\n"
        b"    machine walk(buf: @[u8], pos: u64, lit: @[u8], i: u64) -> bool\n"
        b"    requires pos <= buf.length, lit.length <= buf.length - pos terminates? {\n"
        b"        transition i < lit.length { true -> step(buf, pos, lit, i), _ -> true }\n"
        b"    }\n"
        b"    machine step(buf: @[u8], pos: u64, lit: @[u8], i: u64) -> bool\n"
        b"    requires pos <= buf.length, lit.length <= buf.length - pos, i < lit.length terminates? {\n"
        b"        transition buf[pos + i] == lit[i] { true -> walk(buf, pos, lit, i + 1), _ -> false }\n"
        b"    }\n"
        b"}\n"
        b"machine find_from(buf: @[u8], lim: u64, start: u64, lit: @[u8]) -> u64 terminates? {\n"
        b"    transition lim <= buf.length && lit.length > 0 && start <= lim && lit.length <= lim - start {\n"
        b"        true -> walk(buf, lim, start, lit),\n"
        b"        _ -> lim\n"
        b"    }\n"
        b"    machine walk(buf: @[u8], lim: u64, pos: u64, lit: @[u8]) -> u64\n"
        b"    requires lim <= buf.length, lit.length > 0, lit.length <= lim terminates? {\n"
        b"        transition pos <= lim - lit.length {\n"
        b"            true -> {\n"
        b"                match match_at(buf, lim, pos, lit) {\n"
        b"                    true -> pos,\n"
        b"                    _ -> walk(buf, lim, pos + 1, lit)\n"
        b"                }\n"
        b"            },\n"
        b"            _ -> lim\n"
        b"        }\n"
        b"    }\n"
        b"}\n"
        b"machine accept_span(lim: u64, ns: u64, nlen: u64, off: u64) -> u64\n"
        b"requires lim <= 64, ns <= lim, nlen <= lim, off <= 128 terminates? {\n"
        b"    let rem: u64 = lim - nlen;\n"
        b"    rem + ns + off\n"
        b"}\n"
        b"machine clamp_and_splice(lim: u64, ns: u64, ne0: u64, s0: u64, sl: u64) -> u64\n"
        b"requires lim <= 64, ns < lim, s0 <= lim, sl <= lim - s0 terminates? {\n"
        b"    let ne: u64 = match ne0 <= lim { true -> ne0, _ -> lim };\n"
        b"    let nlen: u64 = match ne >= ns { true -> ne - ns, _ -> 0 };\n"
        b"    let s1: u64 = s0 + sl;\n"
        b"    let tail: u64 = lim - s1;\n"
        b"    let a: u64 = accept_span(lim, ns, nlen, ne + 8);\n"
        b"    match a == 22 && tail == 3 { true -> 25, _ -> 0 }\n"
        b"}\n"
        b"machine main() -> u8 terminates? {\n"
        b"    let hay: [u8; 6] = \"abcdef\";\n"
        b"    let pos: u64 = find_from(@hay[..], 6, 1, \"de\");\n"
        b"    let v: u64 = clamp_and_splice(10, 2, 7, 3, 4);\n"
        b"    match pos == 3 && v == 25 { true -> 42, _ -> 7 }\n"
        b"}\n"
    )
    neg_sum_inclusive_oob = (
        b"machine bad(dst: @mutable [u8; 16], base: u64, s: @[u8], i: u64)\n"
        b"requires base <= 16, s.length <= 16 - base, i <= s.length terminates? {\n"
        b"    dst[base + i] = 1;\n"
        b"}\n"
        b"machine main() -> u8 { mutable d: [u8; 16]; bad(@mutable d, 0, \"a\", 1); 0 }\n"
    )
    neg_sum_unguarded_call = (
        b"machine need(base: u64, s: @[u8]) -> u64 requires base <= 16, s.length <= 16 - base { base }\n"
        b"machine bad(base: u64, s: @[u8]) -> u64 requires base <= 16 { need(base, s) }\n"
        b"machine main() -> u8 { _ = bad(8, \"abcdefghij\"); 0 }\n"
    )
    neg_slice_to_scalar_unguarded = (
        b"machine need(lim: u64, lit: @[u8]) -> u64 requires lit.length <= lim { lim }\n"
        b"machine bad(lim: u64, lit: @[u8]) -> u64 { need(lim, lit) }\n"
        b"machine main() -> u8 { _ = bad(1, \"abc\"); 0 }\n"
    )
    neg_u64_below_max_zero_sub = (
        b"machine bad(lim: u64, pos: u64, step: u64) -> u64 requires step <= lim {\n"
        b"    transition pos <= lim - step { true -> pos + 1, _ -> 0 }\n"
        b"}\n"
        b"machine main() -> u8 { _ = bad(10, 5, 0); 0 }\n"
    )
    neg_match_upper_weak_arm = (
        b"machine need(lim: u64, x: u64) -> u64 requires x <= lim { x }\n"
        b"machine bad(lim: u64, ne0: u64) -> u64 {\n"
        b"    let ne: u64 = match ne0 <= lim { true -> ne0, _ -> ne0 };\n"
        b"    need(lim, ne)\n"
        b"}\n"
        b"machine main() -> u8 { _ = bad(5, 9); 0 }\n"
    )
    neg_var_sum_left_unguarded = (
        b"machine bad(src_len: u64, s0: u64, sl: u64) -> u64 requires s0 <= 10, sl <= 10 {\n"
        b"    let s1: u64 = s0 + sl;\n"
        b"    src_len - s1\n"
        b"}\n"
        b"machine main() -> u8 { _ = bad(5, 4, 4); 0 }\n"
    )
    neg_transitive_guard_inclusive_strict = (
        b"machine need(buf: @[u8], pos: u64) -> u8 requires pos < buf.length { buf[pos] }\n"
        b"machine bad(buf: @[u8], lim: u64, pos: u64) -> u8 {\n"
        b"    transition lim <= buf.length && pos <= lim { true -> need(buf, pos), _ -> 0 }\n"
        b"}\n"
        b"machine main() -> u8 { _ = bad(\"ab\", 2, 2); 0 }\n"
    )
    return (
        [
            ("slice-sum-ceiling-and-strict-slack", encode([("app", 1)], [], [(0, pos_slice_sum)], 0, b"main", paths=["main.omg"])[0], 42),
            ("slice-length-to-scalar-and-match-upper", encode([("app", 1)], [], [(0, pos_slice_scalar_and_match)], 0, b"main", paths=["main.omg"])[0], 42),
        ],
        [
            ("slice-sum-ceiling-inclusive-oob-refused", encode([("app", 1)], [], [(0, neg_sum_inclusive_oob)], 0, b"main", paths=["main.omg"])[0], 2),
            ("slice-sum-ceiling-unguarded-call-refused", encode([("app", 1)], [], [(0, neg_sum_unguarded_call)], 0, b"main", paths=["main.omg"])[0], 2),
            ("slice-length-to-scalar-unguarded-refused", encode([("app", 1)], [], [(0, neg_slice_to_scalar_unguarded)], 0, b"main", paths=["main.omg"])[0], 2),
            ("u64-below-max-zero-subtrahend-refused", encode([("app", 1)], [], [(0, neg_u64_below_max_zero_sub)], 0, b"main", paths=["main.omg"])[0], 2),
            ("match-upper-weak-arm-refused", encode([("app", 1)], [], [(0, neg_match_upper_weak_arm)], 0, b"main", paths=["main.omg"])[0], 2),
            ("variable-sum-left-sum-unguarded-refused", encode([("app", 1)], [], [(0, neg_var_sum_left_unguarded)], 0, b"main", paths=["main.omg"])[0], 2),
            ("transitive-guard-order-inclusive-strict-refused", encode([("app", 1)], [], [(0, neg_transitive_guard_inclusive_strict)], 0, b"main", paths=["main.omg"])[0], 2),
        ],
    )


def block_let_match_and_literal_slice_extent_cases():
    pos_block_match_and_extent = (
        b"data State { a: u8; b: u64; }\n"
        b"machine check_pair(buf: @[u8], p: u64) -> u8\n"
        b"requires p <= buf.length, p <= 2560, 64 <= buf.length - p terminates? {\n"
        b"    let off: u64 = p + 63;\n"
        b"    buf[off]\n"
        b"}\n"
        b"machine run(flag: bool, s: @mutable State, buf: @[u8], p: u64) -> u8 terminates? {\n"
        b"    let ok: bool = match flag {\n"
        b"        true -> { s.a = 1; true },\n"
        b"        _ -> {\n"
        b"            s.a = 2;\n"
        b"            s.b == 9\n"
        b"        }\n"
        b"    };\n"
        b"    let v: u64 = match flag {\n"
        b"        true -> 10,\n"
        b"        _ -> { s.b = 3; 20 }\n"
        b"    };\n"
        b"    transition p <= buf.length && p <= 2560 && 64 <= buf.length - p {\n"
        b"        true -> {\n"
        b"            let b: u8 = check_pair(buf, p);\n"
        b"            let bonus: u8 = match ok {\n"
        b"                true -> { s.a = 3; 2 },\n"
        b"                _ -> { s.a = 9; 0 }\n"
        b"            };\n"
        b"            match s.a == 3 && s.b == 9 && v == 10 && b == 120 && bonus == 2 { true -> 42, _ -> 7 }\n"
        b"        },\n"
        b"        _ -> 1\n"
        b"    }\n"
        b"}\n"
        b"machine main() -> u8 terminates? {\n"
        b"    mutable s: State;\n"
        b"    s.b = 9;\n"
        b"    mutable buf: [u8; 64];\n"
        b"    buf[63] = 120;\n"
        b"    run(true, @mutable s, @buf[..], 0)\n"
        b"}\n"
    )
    neg_missing_value = (
        b"data State { a: u8; }\n"
        b"machine bad(flag: bool, s: @mutable State) -> u8 {\n"
        b"    let ok: bool = match flag { true -> { s.a = 1; }, _ -> { s.a = 2; false } };\n"
        b"    match ok { true -> 1, _ -> 0 }\n"
        b"}\n"
        b"machine main() -> u8 { mutable s: State; bad(true, @mutable s) }\n"
    )
    neg_wrong_type = (
        b"data State { a: u8; }\n"
        b"machine bad(flag: bool, s: @mutable State) -> u8 {\n"
        b"    let ok: bool = match flag { true -> { s.a = 1; 5 }, _ -> { s.a = 2; false } };\n"
        b"    match ok { true -> 1, _ -> 0 }\n"
        b"}\n"
        b"machine main() -> u8 { mutable s: State; bad(true, @mutable s) }\n"
    )
    neg_compound_expr = (
        b"data State { a: u8; }\n"
        b"machine bad(flag: bool, s: @mutable State) -> u64 {\n"
        b"    let x: u64 = match flag { true -> { s.a = 1; 1 }, _ -> { s.a = 2; 2 } } + 3;\n"
        b"    x\n"
        b"}\n"
        b"machine main() -> u8 { mutable s: State; _ = bad(true, @mutable s); 0 }\n"
    )
    neg_compound_unit_arms = (
        b"data State { a: u8; }\n"
        b"machine bad(flag: bool, s: @mutable State) -> u64 {\n"
        b"    let x: u64 = match flag { true -> { s.a = 1; }, _ -> { s.a = 2; } } + 3;\n"
        b"    x\n"
        b"}\n"
        b"machine main() -> u8 { mutable s: State; _ = bad(true, @mutable s); 0 }\n"
    )
    neg_literal_extent_unguarded = (
        b"machine need(buf: @[u8], p: u64) -> u8 requires p <= buf.length, 64 <= buf.length - p { 0 }\n"
        b"machine bad(buf: @[u8], p: u64) -> u8 requires p <= buf.length { need(buf, p) }\n"
        b"machine main() -> u8 { mutable b: [u8; 8]; bad(@b[..], 0) }\n"
    )
    return (
        [
            ("block-armed-let-match-and-literal-slice-extent", encode([("app", 1)], [], [(0, pos_block_match_and_extent)], 0, b"main", paths=["main.omg"])[0], 42),
        ],
        [
            ("block-armed-let-match-missing-value-refused", encode([("app", 1)], [], [(0, neg_missing_value)], 0, b"main", paths=["main.omg"])[0], 1),
            ("block-armed-let-match-wrong-type-refused", encode([("app", 1)], [], [(0, neg_wrong_type)], 0, b"main", paths=["main.omg"])[0], 1),
            ("block-armed-let-match-compound-expr-refused", encode([("app", 1)], [], [(0, neg_compound_expr)], 0, b"main", paths=["main.omg"])[0], 1),
            ("block-armed-let-match-compound-unit-refused", encode([("app", 1)], [], [(0, neg_compound_unit_arms)], 0, b"main", paths=["main.omg"])[0], 2),
            ("literal-slice-extent-diff-unguarded-refused", encode([("app", 1)], [], [(0, neg_literal_extent_unguarded)], 0, b"main", paths=["main.omg"])[0], 2),
        ],
    )


def nat_ranking_and_owned_record_cases():
    nat_core = (
        b"public machine Nat::Descending(value: u64) -> u64;\n"
        b"public machine Nat::IncreasingTo(cursor: u64, limit: u64) -> u64;\n"
    )
    pos_nat_and_owned = (
        b"use {omega}/language/core/math/nat.omg;\n"
        b"const CAP: u64 = 4u64;\n"
        b"data Boxed { len: u64; step: u64; acc: u64; }\n"
        b"machine init() -> Boxed {\n"
        b"    mutable b: Boxed;\n"
        b"    b.len = 0u64;\n"
        b"    b.step = 0u64;\n"
        b"    b.acc = 0u64;\n"
        b"    b\n"
        b"}\n"
        b"machine fill_const(b: @mutable Boxed) {\n"
        b"    go(b, 0u64)\n"
        b"    machine go(b: @mutable Boxed, idx: u64)\n"
        b"    requires idx <= 4u64\n"
        b"    terminates by idx -> |nat|::Nat::IncreasingTo(4u64) {\n"
        b"        transition idx < 4u64 { true -> step(b, idx), _ -> done() }\n"
        b"    }\n"
        b"    machine step(b: @mutable Boxed, idx: u64)\n"
        b"    requires idx < 4u64\n"
        b"    terminates by idx -> |nat|::Nat::IncreasingTo(4u64) {\n"
        b"        b.acc = idx;\n"
        b"        go(b, idx + 1u64)\n"
        b"    }\n"
        b"    machine done() {}\n"
        b"}\n"
        b"machine sum_span(data: @[u8], start: u64, len: u64) -> u64 {\n"
        b"    transition start <= data.length && len <= data.length - start {\n"
        b"        true -> run(data, start, start + len, 0u64),\n"
        b"        _ -> 0u64\n"
        b"    }\n"
        b"    machine run(data: @[u8], pos: u64, end: u64, acc: u64) -> u64\n"
        b"    requires pos <= end && end <= data.length\n"
        b"    terminates by pos -> |nat|::Nat::IncreasingTo(end) {\n"
        b"        transition pos < end { true -> feed(data, pos, end, acc), _ -> acc }\n"
        b"    }\n"
        b"    machine feed(data: @[u8], pos: u64, end: u64, acc: u64) -> u64\n"
        b"    requires pos < end && end <= data.length\n"
        b"    terminates by pos -> |nat|::Nat::IncreasingTo(end) {\n"
        b"        let next: u64 = pos + 1u64;\n"
        b"        let add: u64 = acc +% (data[pos] as u64);\n"
        b"        run(data, next, end, add)\n"
        b"    }\n"
        b"}\n"
        b"machine countdown(rem: u64) -> u64\n"
        b"requires rem >= 1u64 && rem <= 8u64\n"
        b"terminates by rem -> |nat|::Nat::Descending {\n"
        b"    transition rem == 1u64 { true -> 10u64, _ -> next(rem) }\n"
        b"    machine next(r: u64) -> u64\n"
        b"    requires r >= 2u64 && r <= 8u64\n"
        b"    terminates by r -> |nat|::Nat::Descending {\n"
        b"        let prev: u64 = r - 1u64;\n"
        b"        countdown(prev)\n"
        b"    }\n"
        b"}\n"
        b"machine touch_acc(b: @mutable Boxed) { b.acc = 9u64; }\n"
        b"machine check_eq_and_excl(b: @mutable Boxed) -> u64\n"
        b"requires b.len <= CAP && b.step < 16u64 {\n"
        b"    transition b.len == CAP {\n"
        b"        true -> at_cap(b),\n"
        b"        _ -> below_cap(b)\n"
        b"    }\n"
        b"    machine at_cap(b: @mutable Boxed) -> u64\n"
        b"    requires b.len == CAP && b.step < 16u64 {\n"
        b"        transition b.step + 1u64 == 16u64 { true -> 99u64, _ -> adv(b) }\n"
        b"    }\n"
        b"    machine adv(b: @mutable Boxed) -> u64\n"
        b"    requires b.step < 15u64 {\n"
        b"        touch_acc(b);\n"
        b"        b.step = b.step + 1u64;\n"
        b"        b.step\n"
        b"    }\n"
        b"    machine below_cap(b: @mutable Boxed) -> u64\n"
        b"    requires b.len < CAP {\n"
        b"        b.len = b.len + 1u64;\n"
        b"        b.len\n"
        b"    }\n"
        b"}\n"
        b"machine run_eq(b: @mutable Boxed) -> u64 {\n"
        b"    transition b.len <= CAP && b.step < 16u64 {\n"
        b"        true -> check_eq_and_excl(b),\n"
        b"        _ -> 0u64\n"
        b"    }\n"
        b"}\n"
        b"machine main() -> u8 {\n"
        b"    mutable b: Boxed = init();\n"
        b"    fill_const(@mutable b);\n"
        b"    b.len = 0u64;\n"
        b"    b.step = 0u64;\n"
        b"    let r1: u64 = run_eq(@mutable b);\n"
        b"    b.len = CAP;\n"
        b"    b.step = 0u64;\n"
        b"    let r2: u64 = run_eq(@mutable b);\n"
        b"    let buf: [u8; 4] = \"abcd\";\n"
        b"    let s: u64 = sum_span(@buf[..], 1u64, 2u64);\n"
        b"    let c: u64 = countdown(4u64);\n"
        b"    match b.acc == 9u64 && r1 == 1u64 && r2 == 1u64 && s == 197u64 && c == 10u64 { true -> 42, _ -> 7 }\n"
        b"}\n"
    )
    neg_unbounded_inc = (
        b"use {omega}/language/core/math/nat.omg;\n"
        b"machine loop(idx: u64) -> u8\n"
        b"requires idx <= 10u64\n"
        b"terminates by idx -> |nat|::Nat::IncreasingTo(8u64) {\n"
        b"    transition idx <= 8u64 { true -> loop(idx + 1u64), _ -> 0 }\n"
        b"}\n"
        b"machine main() -> u8 { loop(0u64) }\n"
    )
    neg_changed_limit = (
        b"use {omega}/language/core/math/nat.omg;\n"
        b"machine loop(idx: u64, limit: u64) -> u8\n"
        b"requires idx <= limit && limit <= 10u64\n"
        b"terminates by idx -> |nat|::Nat::IncreasingTo(limit) {\n"
        b"    transition idx < limit && limit < 10u64 { true -> loop(idx + 1u64, limit + 1u64), _ -> 0 }\n"
        b"}\n"
        b"machine main() -> u8 { loop(0u64, 5u64) }\n"
    )
    neg_fake_nat = (
        b"use fake_nat.omg as nat;\n"
        b"machine loop(x: u64) -> u8\n"
        b"terminates by x -> |nat|::Nat::Descending {\n"
        b"    transition x == 0u64 { true -> 0, _ -> loop(x - 1u64) }\n"
        b"}\n"
        b"machine main() -> u8 { loop(2u64) }\n"
    )
    fake_nat_mod = b"public machine Nat::Descending(v: u64) -> u64;\n"
    neg_copy_non_copy = (
        b"data Boxed { len: u64; }\n"
        b"machine init() -> Boxed { mutable b: Boxed; b.len = 1u64; b }\n"
        b"machine main() -> u8 { let a: Boxed = init(); let b: Boxed = a; match b.len == 1u64 { true -> 42, _ -> 1 } }\n"
    )
    neg_wrong_boundary = (
        b"machine need(x: u64) -> u8 requires x < 64u64 { 42 }\n"
        b"machine bad(x: u64) -> u8 requires x <= 64u64 {\n"
        b"    transition x == 63u64 { true -> 1, _ -> need(x) }\n"
        b"}\n"
        b"machine main() -> u8 { bad(64u64) }\n"
    )
    neg_sub_floor = (
        b"machine need(x: u64) -> u8 requires x >= 1u64 { 42 }\n"
        b"machine bad(r: u64) -> u8 requires r >= 1u64 && r <= 8u64 { need(r - 1u64) }\n"
        b"machine main() -> u8 { bad(1u64) }\n"
    )
    neg_same_field_clobber = (
        b"data Boxed { step: u64; acc: u64; }\n"
        b"machine clobber_step(b: @mutable Boxed) { b.step = 18446744073709551615u64; }\n"
        b"machine bad(b: @mutable Boxed) -> u64 requires b.step < 15u64 {\n"
        b"    clobber_step(b);\n"
        b"    b.step + 1u64\n"
        b"}\n"
        b"machine main() -> u8 { mutable b: Boxed; _ = bad(@mutable b); 0 }\n"
    )
    pkgs = [("app", 0), ("omega", 1)]
    return (
        [
            ("nat-ranking-views-and-owned-record-return",
             encode(pkgs, [], [(0, pos_nat_and_owned), (1, nat_core)], 0, b"main", paths=["main.omg", "math/nat.omg"])[0], 42),
        ],
        [
            ("nat-increasing-to-unbounded-step-refused",
             encode(pkgs, [], [(0, neg_unbounded_inc), (1, nat_core)], 0, b"main", paths=["main.omg", "math/nat.omg"])[0], 2),
            ("nat-increasing-to-changed-limit-refused",
             encode(pkgs, [], [(0, neg_changed_limit), (1, nat_core)], 0, b"main", paths=["main.omg", "math/nat.omg"])[0], 2),
            ("nat-fake-module-ranking-refused",
             encode([("app", 0)], [], [(0, neg_fake_nat), (0, fake_nat_mod)], 0, b"main", paths=["main.omg", "fake_nat.omg"])[0], 2),
            ("non-copy-record-copy-local-refused",
             encode([("app", 1)], [], [(0, neg_copy_non_copy)], 0, b"main", paths=["main.omg"])[0], 2),
            ("place-not-equal-wrong-boundary-refused",
             encode([("app", 1)], [], [(0, neg_wrong_boundary)], 0, b"main", paths=["main.omg"])[0], 2),
            ("subtraction-floor-insufficient-refused",
             encode([("app", 1)], [], [(0, neg_sub_floor)], 0, b"main", paths=["main.omg"])[0], 2),
            ("callee-mutating-same-field-refused",
             encode([("app", 1)], [], [(0, neg_same_field_clobber)], 0, b"main", paths=["main.omg"])[0], 2),
        ],
    )


def field_postcondition_slice_extent_and_shared_ref_cases():
    pos = (
        b"data State { a: u64; b: u64; c: u64; }\n"
        b"data Req { flag: bool; a: u64; b: u64; }\n"
        b"machine touch_c(s: @mutable State) { s.c = 7u64; }\n"
        b"machine reset_state(s: @mutable State)\n"
        b"ensures s.a == 0u64 && s.b <= 4u64 {\n"
        b"    s.a = 0u64;\n"
        b"    s.b = 3u64;\n"
        b"    touch_c(s);\n"
        b"}\n"
        b"machine skip_header(buf: @[u8], pos: u64, l: u64) -> u64\n"
        b"requires pos < 1000u64, pos + 4u64 <= buf.length {\n"
        b"    let next: u64 = pos + 4u64;\n"
        b"    let mid: u64 = pos + 2u64;\n"
        b"    let rem_mid: u64 = buf.length - mid;\n"
        b"    transition l <= 1000u64 && l <= buf.length - next && rem_mid >= 2u64 {\n"
        b"        true -> (next + l),\n"
        b"        _ -> 0u64\n"
        b"    }\n"
        b"}\n"
        b"machine validate_req(req: @Req) -> u8 {\n"
        b"    transition {\n"
        b"        req.flag -> 1,\n"
        b"        req.a > 10u64 || req.b > 20u64 -> 2,\n"
        b"        _ -> accept_req(req)\n"
        b"    }\n"
        b"    machine accept_req(r: @Req) -> u8\n"
        b"    requires r.a <= 10u64, r.b <= 20u64 {\n"
        b"        let sum: u64 = r.a + r.b;\n"
        b"        transition sum == 15u64 { true -> 42, _ -> 3 }\n"
        b"    }\n"
        b"}\n"
        b"machine main() -> u8 {\n"
        b"    mutable s: State;\n"
        b"    s.a = 9u64; s.b = 9u64; s.c = 0u64;\n"
        b"    reset_state(@mutable s);\n"
        b"    let buf: [u8; 8] = [1, 2, 3, 4, 5, 6, 7, 8];\n"
        b"    let end: u64 = skip_header(@buf[0..8], 1u64, 2u64);\n"
        b"    mutable req: Req;\n"
        b"    req.flag = false; req.a = 5u64; req.b = 10u64;\n"
        b"    let ok: u8 = validate_req(@req);\n"
        b"    transition s.a == 0u64 && s.b == 3u64 && s.c == 7u64 && end == 7u64 && ok == 42 {\n"
        b"        true -> 42,\n"
        b"        _ -> 1\n"
        b"    }\n"
        b"}\n"
    )
    neg_wrong_lit = (
        b"data State { a: u64; }\n"
        b"machine bad(s: @mutable State) ensures s.a == 0u64 { s.a = 1u64; }\n"
        b"machine main() -> u8 { mutable s: State; bad(@mutable s); 0 }\n"
    )
    neg_clobbered = (
        b"data State { a: u64; }\n"
        b"machine clobber(s: @mutable State) { s.a = 9u64; }\n"
        b"machine bad(s: @mutable State) ensures s.a == 0u64 { s.a = 0u64; clobber(s); }\n"
        b"machine main() -> u8 { mutable s: State; bad(@mutable s); 0 }\n"
    )
    neg_transfer = (
        b"data State { a: u64; }\n"
        b"machine helper(s: @mutable State) { s.a = 9u64; }\n"
        b"machine bad(s: @mutable State) ensures s.a == 0u64 {\n"
        b"    s.a = 0u64;\n"
        b"    transition { _ -> helper(s) }\n"
        b"}\n"
        b"machine main() -> u8 { mutable s: State; bad(@mutable s); 0 }\n"
    )
    neg_slice_over = (
        b"machine bad(buf: @[u8], pos: u64) -> u64\n"
        b"requires pos < 1000u64, pos + 4u64 <= buf.length {\n"
        b"    let next: u64 = pos + 5u64;\n"
        b"    buf.length - next\n"
        b"}\n"
        b"machine main() -> u8 { let buf: [u8; 8] = [0,0,0,0,0,0,0,0]; _ = bad(@buf[0..8], 0u64); 0 }\n"
    )
    neg_slice_strict = (
        b"machine bad(buf: @[u8], pos: u64) -> u8\n"
        b"requires pos < 1000u64, pos + 4u64 <= buf.length {\n"
        b"    let next: u64 = pos + 4u64;\n"
        b"    buf[next]\n"
        b"}\n"
        b"machine main() -> u8 { let buf: [u8; 8] = [0,0,0,0,0,0,0,0]; bad(@buf[0..8], 0u64) }\n"
    )
    neg_mut_ref_fallthrough = (
        b"data Req { flag: bool; a: u64; }\n"
        b"machine bad(req: @mutable Req) -> u8 {\n"
        b"    transition {\n"
        b"        req.flag -> 1,\n"
        b"        req.a > 10u64 -> 2,\n"
        b"        _ -> accept(req)\n"
        b"    }\n"
        b"    machine accept(r: @mutable Req) -> u8 requires r.a <= 10u64 { 42 }\n"
        b"}\n"
        b"machine main() -> u8 { mutable r: Req; bad(@mutable r) }\n"
    )
    return (
        [
            ("field-postcondition-slice-extent-and-shared-ref",
             encode([("app", 0)], [], [(0, pos)], 0, b"main", paths=["main.omg"])[0], 42),
        ],
        [
            ("exit-place-wrong-literal-refused",
             encode([("app", 0)], [], [(0, neg_wrong_lit)], 0, b"main", paths=["main.omg"])[0], 1),
            ("exit-place-clobbered-by-call-refused",
             encode([("app", 0)], [], [(0, neg_clobbered)], 0, b"main", paths=["main.omg"])[0], 2),
            ("exit-place-transfer-refused",
             encode([("app", 0)], [], [(0, neg_transfer)], 0, b"main", paths=["main.omg"])[0], 2),
            ("slice-extent-overflow-sub-refused",
             encode([("app", 0)], [], [(0, neg_slice_over)], 0, b"main", paths=["main.omg"])[0], 2),
            ("slice-extent-at-most-strict-index-refused",
             encode([("app", 0)], [], [(0, neg_slice_strict)], 0, b"main", paths=["main.omg"])[0], 2),
            ("mutable-ref-fallthrough-refused",
             encode([("app", 0)], [], [(0, neg_mut_ref_fallthrough)], 0, b"main", paths=["main.omg"])[0], 2),
        ],
    )


def callee_exit_bounds_and_slice_length_sum_cases():
    pos = (
        b"machine fill_rev(tmp: @mutable [u8; 20], v: u64, k: u64) -> u64\n"
        b"requires k <= 20\n"
        b"ensures result <= 20 terminates? {\n"
        b"    transition k == 0 && v == 0 {\n"
        b"        true -> { tmp[0] = 48; 1 },\n"
        b"        _ -> loop_d(tmp, v, k)\n"
        b"    }\n"
        b"    machine loop_d(tmp: @mutable [u8; 20], v: u64, k: u64) -> u64\n"
        b"    requires k <= 20\n"
        b"    ensures result <= 20 terminates? {\n"
        b"        transition v > 0 && k < 20 {\n"
        b"            true -> {\n"
        b"                tmp[k] = (48 + (v % 10)) as u8;\n"
        b"                loop_d(tmp, v / 10, k + 1)\n"
        b"            },\n"
        b"            _ -> k\n"
        b"        }\n"
        b"    }\n"
        b"}\n"
        b"machine count_ok(k: u64) -> u64 requires k <= 20 { k }\n"
        b"machine finish_sum(base: u64, alen: u64) -> u64\n"
        b"requires base <= 512, alen <= 512 - base { base + alen }\n"
        b"machine copy_sum(arg: @[u8], base: u64) -> u64\n"
        b"requires base <= 512, arg.length <= 512 - base {\n"
        b"    finish_sum(base, arg.length)\n"
        b"}\n"
        b"machine check_sep(path: @[u8], plen: u64) -> bool\n"
        b"requires plen <= path.length {\n"
        b"    transition plen == path.length { true -> true, _ -> (path[plen] == 47) }\n"
        b"}\n"
        b"machine check_pref(path: @[u8], pref: @[u8]) -> bool\n"
        b"requires pref.length <= path.length {\n"
        b"    check_sep(path, pref.length)\n"
        b"}\n"
        b"machine hx(n: u8) -> u8 requires n < 16 {\n"
        b"    transition n < 10 { true -> (48 + n), _ -> (87 + n) }\n"
        b"}\n"
        b"machine chain_sub(raw: @[u8], nul_pos: u64, tab: u64) -> u8\n"
        b"requires nul_pos < raw.length {\n"
        b"    transition tab < nul_pos {\n"
        b"        true -> need_le(raw, tab),\n"
        b"        _ -> 0\n"
        b"    }\n"
        b"    machine need_le(s: @[u8], t: u64) -> u8 requires t < s.length {\n"
        b"        transition s[t] == 99 { true -> 1, _ -> 0 }\n"
        b"    }\n"
        b"}\n"
        b"machine main() -> u8 {\n"
        b"    mutable tmp: [u8; 20] = [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0];\n"
        b"    let cnt: u64 = fill_rev(@mutable tmp, 1234, 0);\n"
        b"    let c2: u64 = count_ok(cnt);\n"
        b"    let s: u64 = copy_sum(\"abc\", 10);\n"
        b"    let ok: bool = check_pref(\"foo/bar\", \"foo\");\n"
        b"    let h: u8 = hx(10);\n"
        b"    let ch: u8 = chain_sub(\"abcdef\", 4, 2);\n"
        b"    transition c2 == 4 && s == 13 && ok && h == 97 && ch == 1 { true -> 42, _ -> 1 }\n"
        b"}\n"
    )
    neg_too_wide = (
        b"machine wide() -> u64 ensures result <= 25 { 10 }\n"
        b"machine need(k: u64) -> u8 requires k <= 20 { 42 }\n"
        b"machine main() -> u8 { let c: u64 = wide(); need(c) }\n"
    )
    neg_no_exit = (
        b"machine plain() -> u64 { 10 }\n"
        b"machine need(k: u64) -> u8 requires k <= 20 { 42 }\n"
        b"machine main() -> u8 { let c: u64 = plain(); need(c) }\n"
    )
    neg_weaker_transfer = (
        b"machine helper() -> u64 ensures result <= 25 { 10 }\n"
        b"machine bad() -> u64 ensures result <= 20 {\n"
        b"    transition { _ -> helper() }\n"
        b"}\n"
        b"machine main() -> u8 { _ = bad(); 0 }\n"
    )
    neg_sum_too_tight = (
        b"machine finish_sum(base: u64, alen: u64) -> u64\n"
        b"requires base <= 512, alen <= 512 - base { base + alen }\n"
        b"machine bad(arg: @[u8], base: u64) -> u64\n"
        b"requires base <= 512, arg.length <= 513 - base {\n"
        b"    finish_sum(base, arg.length)\n"
        b"}\n"
        b"machine main() -> u8 { _ = bad(\"a\", 1); 0 }\n"
    )
    neg_slice_strict = (
        b"machine need_lt(path: @[u8], plen: u64) -> u8 requires plen < path.length { path[plen] }\n"
        b"machine bad(path: @[u8], pref: @[u8]) -> u8 requires pref.length <= path.length {\n"
        b"    need_lt(path, pref.length)\n"
        b"}\n"
        b"machine main() -> u8 { bad(\"abc\", \"abc\") }\n"
    )
    neg_u8_left_overflow = (
        b"machine bad(n: u8) -> u8 requires n < 16 { 250 + n }\n"
        b"machine main() -> u8 { bad(1) }\n"
    )
    neg_guard_entry_inclusive_strict = (
        b"machine bad(raw: @[u8], nul_pos: u64, tab: u64) -> u8\n"
        b"requires nul_pos <= raw.length {\n"
        b"    transition tab <= nul_pos { true -> raw[tab], _ -> 0 }\n"
        b"}\n"
        b"machine main() -> u8 { bad(\"abc\", 3, 3) }\n"
    )
    return (
        [
            ("callee-exit-bounds-and-slice-length-sum",
             encode([("app", 0)], [], [(0, pos)], 0, b"main", paths=["main.omg"])[0], 42),
        ],
        [
            ("callee-exit-bound-too-wide-refused",
             encode([("app", 0)], [], [(0, neg_too_wide)], 0, b"main", paths=["main.omg"])[0], 2),
            ("callee-without-exit-bound-refused",
             encode([("app", 0)], [], [(0, neg_no_exit)], 0, b"main", paths=["main.omg"])[0], 2),
            ("transfer-weaker-exit-bound-refused",
             encode([("app", 0)], [], [(0, neg_weaker_transfer)], 0, b"main", paths=["main.omg"])[0], 2),
            ("sum-ceiling-slice-length-too-tight-refused",
             encode([("app", 0)], [], [(0, neg_sum_too_tight)], 0, b"main", paths=["main.omg"])[0], 2),
            ("slice-length-order-strict-from-inclusive-refused",
             encode([("app", 0)], [], [(0, neg_slice_strict)], 0, b"main", paths=["main.omg"])[0], 2),
            ("u8-literal-left-add-overflow-refused",
             encode([("app", 0)], [], [(0, neg_u8_left_overflow)], 0, b"main", paths=["main.omg"])[0], 2),
            ("guard-to-entry-inclusive-cannot-prove-strict-refused",
             encode([("app", 0)], [], [(0, neg_guard_entry_inclusive_strict)], 0, b"main", paths=["main.omg"])[0], 2),
        ],
    )


def wide_u64_sum_and_slice_sum_successor_cases():
    pos = (
        b"data Acc [copy] { total_bytes: u64; }\n"
        b"machine add_large(acc: Acc, bytes_per_blob: u64) -> u64 {\n"
        b"    match acc.total_bytes <= 1000000000000 && bytes_per_blob <= 1000000000000 {\n"
        b"        true -> acc.total_bytes + bytes_per_blob,\n"
        b"        _ -> 0\n"
        b"    }\n"
        b"}\n"
        b"machine advance_lit(buf: @[u8], p: u64, lit: @[u8]) -> u64\n"
        b"requires p <= buf.length, lit.length <= buf.length - p {\n"
        b"    p + lit.length\n"
        b"}\n"
        b"machine advance_delim(buf: @[u8], d_start: u64, plen: u64) -> u64\n"
        b"requires d_start <= buf.length, plen < buf.length - d_start {\n"
        b"    d_start + plen + 1\n"
        b"}\n"
        b"machine main() -> u8 {\n"
        b"    let a: Acc = Acc { total_bytes: 5000000000 };\n"
        b"    let tot: u64 = add_large(a, 7000000000);\n"
        b"    let p1: u64 = advance_lit(\"abcdef\", 2, \"cd\");\n"
        b"    let p2: u64 = advance_delim(\"abcdef\", 1, 3);\n"
        b"    transition tot == 12000000000 && p1 == 4 && p2 == 5 { true -> 42, _ -> 1 }\n"
        b"}\n"
    )
    neg_wide_overflow = (
        b"data Acc [copy] { total_bytes: u64; }\n"
        b"machine bad(acc: Acc, bytes_per_blob: u64) -> u64 {\n"
        b"    match acc.total_bytes <= 10000000000000000000 && bytes_per_blob <= 10000000000000000000 {\n"
        b"        true -> acc.total_bytes + bytes_per_blob,\n"
        b"        _ -> 0\n"
        b"    }\n"
        b"}\n"
        b"machine main() -> u8 { let a: Acc = Acc { total_bytes: 1 }; _ = bad(a, 1); 0 }\n"
    )
    neg_lit_unguarded = (
        b"machine bad(buf: @[u8], p: u64, lit: @[u8]) -> u64\n"
        b"requires p <= buf.length {\n"
        b"    p + lit.length\n"
        b"}\n"
        b"machine main() -> u8 { _ = bad(\"abcd\", 1, \"xy\"); 0 }\n"
    )
    neg_non_strict_plus_one = (
        b"machine bad(buf: @[u8], d_start: u64, plen: u64) -> u64\n"
        b"requires d_start <= buf.length, plen <= buf.length - d_start {\n"
        b"    d_start + plen + 1\n"
        b"}\n"
        b"machine main() -> u8 { _ = bad(\"abcd\", 1, 3); 0 }\n"
    )
    return (
        [
            ("wide-u64-sum-and-slice-sum-successor",
             encode([("app", 0)], [], [(0, pos)], 0, b"main", paths=["main.omg"])[0], 42),
        ],
        [
            ("wide-u64-sum-64bit-overflow-refused",
             encode([("app", 0)], [], [(0, neg_wide_overflow)], 0, b"main", paths=["main.omg"])[0], 2),
            ("slice-length-sum-without-extent-refused",
             encode([("app", 0)], [], [(0, neg_lit_unguarded)], 0, b"main", paths=["main.omg"])[0], 2),
            ("non-strict-slice-sum-plus-one-refused",
             encode([("app", 0)], [], [(0, neg_non_strict_plus_one)], 0, b"main", paths=["main.omg"])[0], 2),
        ],
    )


def scalar_record_field_borrow_cases():
    pos = (
        b"data Inner [copy] { count: u64; tag: u8; }\n"
        b"data Envelope { buf: [u8; 8]; len: u64; inner: Inner; }\n"
        b"data Bounded [copy] requires numerator <= 10 { numerator: u32; }\n"
        b"machine fill_buf(dst: @mutable [u8; 8], dst_len: @mutable u64, v: u8) {\n"
        b"    dst[0] = v;\n"
        b"    dst[1] = v;\n"
        b"    $dst_len = 2;\n"
        b"}\n"
        b"machine bump(cell: @mutable u64, tag: @mutable u8) {\n"
        b"    $cell = 30;\n"
        b"    $tag = 10;\n"
        b"}\n"
        b"machine peek(v: @u32) -> u32 { $v }\n"
        b"machine run(env: @mutable Envelope) -> bool {\n"
        b"    fill_buf(@mutable env.buf, @mutable env.len, 9);\n"
        b"    bump(@mutable env.inner.count, @mutable env.inner.tag);\n"
        b"    env.len == 2 && env.inner.count == 30 && env.inner.tag == 10\n"
        b"}\n"
        b"machine main() -> u8 {\n"
        b"    mutable e: Envelope;\n"
        b"    let ok: bool = run(@mutable e);\n"
        b"    let b: Bounded = Bounded { numerator: 5 };\n"
        b"    let seen: u32 = peek(@b.numerator);\n"
        b"    transition ok && e.buf[0] == 9 && e.buf[1] == 9 && seen == 5 { true -> 42, _ -> 7 }\n"
        b"}\n"
    )
    neg_overlap_mut = (
        b"data Rec { a: u64; b: u64; }\n"
        b"machine two(x: @mutable u64, y: @mutable u64) { $x = 1; $y = 2; }\n"
        b"machine main() -> u8 { mutable r: Rec; two(@mutable r.a, @mutable r.a); 0 }\n"
    )
    neg_overlap_shared = (
        b"data Rec { a: u64; b: u64; }\n"
        b"machine rw(x: @mutable u64, y: @u64) { $x = $y; }\n"
        b"machine main() -> u8 { mutable r: Rec; rw(@mutable r.a, @r.a); 0 }\n"
    )
    neg_nested_invariant = (
        b"data Fraction [copy] requires numerator <= 10 { numerator: u32; }\n"
        b"data Outer { frac: Fraction; }\n"
        b"machine overwrite(v: @mutable u32) { $v = 42u32; }\n"
        b"machine main() -> u8 { mutable o: Outer; overwrite(@mutable o.frac.numerator); 0 }\n"
    )
    neg_sibling_invariant = (
        b"data Bounded [copy] requires lim <= 10 { lim: u32; other: u32; }\n"
        b"machine overwrite(v: @mutable u32) { $v = 42u32; }\n"
        b"machine main() -> u8 { mutable b: Bounded; overwrite(@mutable b.other); 0 }\n"
    )
    return (
        [
            ("scalar-record-field-disjoint-borrow",
             encode([("app", 0)], [], [(0, pos)], 0, b"main", paths=["main.omg"])[0], 42),
        ],
        [
            ("scalar-record-field-overlap-mut-refused",
             encode([("app", 0)], [], [(0, neg_overlap_mut)], 0, b"main", paths=["main.omg"])[0], 1),
            ("scalar-record-field-overlap-shared-refused",
             encode([("app", 0)], [], [(0, neg_overlap_shared)], 0, b"main", paths=["main.omg"])[0], 1),
            ("scalar-record-field-nested-invariant-refused",
             encode([("app", 0)], [], [(0, neg_nested_invariant)], 0, b"main", paths=["main.omg"])[0], 2),
            ("scalar-record-field-sibling-invariant-refused",
             encode([("app", 0)], [], [(0, neg_sibling_invariant)], 0, b"main", paths=["main.omg"])[0], 2),
        ],
    )


def guarded_slice_subrange_cases():
    pos = (
        b"machine sum_slice(s: @[u8]) -> u64 {\n"
        b"    transition s.length == 2 { true -> (s[0] as u64) + (s[1] as u64), _ -> 0 }\n"
        b"}\n"
        b"machine copy_first(dst: @mutable [u8; 4], s: @[u8]) {\n"
        b"    transition s.length > 0 { true -> { dst[0] = s[0]; }, _ -> {} }\n"
        b"}\n"
        b"machine take_sub(src: @[u8], lim: u64, a: u32, b: u32, out: @mutable [u8; 4]) -> u64 {\n"
        b"    let ns: u64 = a as u64;\n"
        b"    let nl: u64 = b as u64;\n"
        b"    let ne: u64 = match lim <= src.length && ns <= lim && nl <= lim - ns { true -> ns + nl, _ -> 0 };\n"
        b"    match lim <= src.length && ns <= ne && ne <= src.length && nl > 0 {\n"
        b"        true -> copy_first(out, @src[ns..ne]),\n"
        b"        _ -> copy_first(out, \"?\")\n"
        b"    };\n"
        b"    match ns <= ne && ne <= src.length {\n"
        b"        true -> sum_slice(@src[ns..ne]),\n"
        b"        _ -> 0\n"
        b"    }\n"
        b"}\n"
        b"machine main() -> u8 {\n"
        b"    let data: [u8; 4] = [5, 20, 22, 9];\n"
        b"    mutable out: [u8; 4];\n"
        b"    let s: u64 = take_sub(@data[..], 4, 1, 2, @mutable out);\n"
        b"    transition s == 42 && out[0] == 20 { true -> 42, _ -> 7 }\n"
        b"}\n"
    )
    neg_no_upper = (
        b"machine take(s: @[u8]) -> u8 { 1 }\n"
        b"machine bad(src: @[u8], ns: u64, ne: u64) -> u8 {\n"
        b"    match ns <= ne { true -> take(@src[ns..ne]), _ -> 0 }\n"
        b"}\n"
        b"machine main() -> u8 { bad(\"abcd\", 1, 3) }\n"
    )
    neg_disjunction = (
        b"machine take(s: @[u8]) -> u8 { 1 }\n"
        b"machine bad(src: @[u8], ns: u64, ne: u64) -> u8 {\n"
        b"    match ns <= ne || ne <= src.length { true -> take(@src[ns..ne]), _ -> 0 }\n"
        b"}\n"
        b"machine main() -> u8 { bad(\"abcd\", 1, 3) }\n"
    )
    neg_mutated_before_subrange = (
        b"machine take(a: u64, s: @[u8]) -> u8 { 1 }\n"
        b"machine bump(v: @mutable u64) -> u64 { $v = 99; 0 }\n"
        b"machine bad(src: @[u8]) -> u8 {\n"
        b"    mutable ne: u64 = 2;\n"
        b"    match ne <= src.length { true -> take(bump(@mutable ne), @src[0..ne]), _ -> 0 }\n"
        b"}\n"
        b"machine main() -> u8 { bad(\"abcd\") }\n"
    )
    return (
        [
            ("guarded-slice-subrange-in-match",
             encode([("app", 0)], [], [(0, pos)], 0, b"main", paths=["main.omg"])[0], 42),
        ],
        [
            ("guarded-slice-subrange-missing-upper-refused",
             encode([("app", 0)], [], [(0, neg_no_upper)], 0, b"main", paths=["main.omg"])[0], 2),
            ("guarded-slice-subrange-disjunction-refused",
             encode([("app", 0)], [], [(0, neg_disjunction)], 0, b"main", paths=["main.omg"])[0], 2),
            ("guarded-slice-subrange-mutated-end-refused",
             encode([("app", 0)], [], [(0, neg_mutated_before_subrange)], 0, b"main", paths=["main.omg"])[0], 2),
        ],
    )


def scalar_slice_extent_and_offset_cases():
    pos = (
        b"machine check_prefix(src: @[u8], start: u64, end: u64) -> u8\n"
        b"requires start < end, end <= src.length {\n"
        b"    transition start + 1 < end && src[start] == 48 {\n"
        b"        true -> pick_radix(src, start, end),\n"
        b"        _ -> 7\n"
        b"    }\n"
        b"}\n"
        b"machine pick_radix(src: @[u8], start: u64, end: u64) -> u8\n"
        b"requires start < end, start + 1 < end, end <= src.length {\n"
        b"    let p: u8 = src[start + 1];\n"
        b"    transition p == 120 {\n"
        b"        true -> walk(src, start + 2, end),\n"
        b"        _ -> 7\n"
        b"    }\n"
        b"}\n"
        b"machine walk(src: @[u8], i: u64, end: u64) -> u8\n"
        b"requires i <= end, end <= src.length {\n"
        b"    transition i < end { true -> src[i], _ -> 42 }\n"
        b"}\n"
        b"machine main() -> u8 {\n"
        b"    let a: u8 = check_prefix(\"0x*\", 0, 3);\n"
        b"    let b: u8 = pick_radix(\"0x\", 0, 2);\n"
        b"    transition a == 42 && b == 42 { true -> 42, _ -> 7 }\n"
        b"}\n"
    )
    neg_unguarded_call = (
        b"machine pick(src: @[u8], start: u64, end: u64) -> u8\n"
        b"requires start < end, start + 1 < end, end <= src.length { src[start + 1] }\n"
        b"machine bad(src: @[u8], start: u64, end: u64) -> u8\n"
        b"requires start < end, end <= src.length { pick(src, start, end) }\n"
        b"machine main() -> u8 { bad(\"0x\", 0, 2) }\n"
    )
    neg_incl_cannot_prove_strict = (
        b"machine pick(src: @[u8], start: u64, end: u64) -> u8\n"
        b"requires start < end, start + 1 < end, end <= src.length { src[start + 1] }\n"
        b"machine bad(src: @[u8], start: u64, end: u64) -> u8\n"
        b"requires start < end, start + 1 <= end, end <= src.length { pick(src, start, end) }\n"
        b"machine main() -> u8 { bad(\"0x\", 0, 2) }\n"
    )
    neg_incl_plus_two = (
        b"machine walk(i: u64, end: u64) -> u8 requires i <= end { 42 }\n"
        b"machine bad(start: u64, end: u64) -> u8\n"
        b"requires start + 1 <= end { walk(start + 2, end) }\n"
        b"machine main() -> u8 { bad(0, 2) }\n"
    )
    neg_oob_plus_two = (
        b"machine bad(src: @[u8], start: u64, end: u64) -> u8\n"
        b"requires start < end, start + 1 < end, end <= src.length { src[start + 2] }\n"
        b"machine main() -> u8 { bad(\"0x\", 0, 2) }\n"
    )
    return (
        [
            ("scalar-slice-extent-and-offset-arithmetic",
             encode([("app", 0)], [], [(0, pos)], 0, b"main", paths=["main.omg"])[0], 42),
        ],
        [
            ("scalar-slice-extent-unguarded-call-refused",
             encode([("app", 0)], [], [(0, neg_unguarded_call)], 0, b"main", paths=["main.omg"])[0], 2),
            ("scalar-slice-extent-incl-to-strict-refused",
             encode([("app", 0)], [], [(0, neg_incl_cannot_prove_strict)], 0, b"main", paths=["main.omg"])[0], 2),
            ("scalar-slice-extent-incl-plus-two-refused",
             encode([("app", 0)], [], [(0, neg_incl_plus_two)], 0, b"main", paths=["main.omg"])[0], 2),
            ("scalar-slice-extent-oob-plus-two-refused",
             encode([("app", 0)], [], [(0, neg_oob_plus_two)], 0, b"main", paths=["main.omg"])[0], 2),
        ],
    )


def signed_i64_range_and_arithmetic_cases():
    pos = (
        b"data Norm [copy] { exp2: i64; }\n"
        b"machine do_sub(sh: u64) -> u64 requires sh >= 12, sh < 64 { sh }\n"
        b"machine pack_normal(e: i64, ovf: bool) -> u64 requires e >= -1022, e <= 1023 {\n"
        b"    let ef: i64 = match ovf { true -> (e + 1), _ -> e };\n"
        b"    transition ef > 1023 {\n"
        b"        true -> 999,\n"
        b"        _ -> ((ef + 1023) as u64) << 52\n"
        b"    }\n"
        b"}\n"
        b"machine pack_sub(e: i64) -> u64 requires e >= -1075, e < -1022 {\n"
        b"    let sh: u64 = (-1011 - e) as u64;\n"
        b"    transition sh < 64 { true -> do_sub(sh), _ -> 0 }\n"
        b"}\n"
        b"machine dispatch_exp(n: Norm) -> u64 {\n"
        b"    let sh: u64 = 2;\n"
        b"    let e: i64 = match n.exp2 > -100000 && n.exp2 < 100000 { true -> n.exp2 + (sh as i64) + 1, _ -> n.exp2 };\n"
        b"    transition {\n"
        b"        e > 1023 -> 999,\n"
        b"        e >= -1022 -> pack_normal(e, false),\n"
        b"        e >= -1075 -> pack_sub(e),\n"
        b"        _ -> 0\n"
        b"    }\n"
        b"}\n"
        b"machine sign_mag(v: i64) -> u64 {\n"
        b"    transition v < 0 {\n"
        b"        true -> neg_small(v),\n"
        b"        _ -> v as u64\n"
        b"    }\n"
        b"    machine neg_small(v: i64) -> u64 requires v < 0 {\n"
        b"        match v >= -100 { true -> (0 - v) as u64, _ -> 100 }\n"
        b"    }\n"
        b"}\n"
        b"machine main() -> u8 {\n"
        b"    let a: u64 = dispatch_exp(Norm { exp2: -1026 });\n"
        b"    let b: u64 = dispatch_exp(Norm { exp2: -1025 });\n"
        b"    let c: u64 = sign_mag(-42);\n"
        b"    let d: u64 = sign_mag(42);\n"
        b"    transition a == 12 && b == (1u64 << 52) && c == 42 && d == 42 { true -> 42, _ -> 7 }\n"
        b"}\n"
    )
    neg_add_unbounded = (
        b"machine bad(e: i64) -> i64 { e + 1 }\n"
        b"machine main() -> u8 { _ = bad(0); 0 }\n"
    )
    neg_sub_unbounded = (
        b"machine bad(e: i64) -> i64 { e - 1 }\n"
        b"machine main() -> u8 { _ = bad(0); 0 }\n"
    )
    neg_cast_maybe_neg = (
        b"machine bad(v: i64) -> u64 requires v >= -1 { v as u64 }\n"
        b"machine main() -> u8 { _ = bad(0); 0 }\n"
    )
    neg_entry_off_by_one = (
        b"machine pack_sub(e: i64) -> u64 requires e >= -1075, e < -1022 { 1 }\n"
        b"machine bad(e: i64) -> u64 {\n"
        b"    transition e >= -1075 && e <= -1022 { true -> pack_sub(e), _ -> 0 }\n"
        b"}\n"
        b"machine main() -> u8 { _ = bad(-1030); 0 }\n"
    )
    neg_sub_shift_off_by_one = (
        b"machine do_sub(sh: u64) -> u64 requires sh >= 12 { sh }\n"
        b"machine bad(e: i64) -> u64 requires e >= -1075, e < -1021 {\n"
        b"    let sh: u64 = (-1011 - e) as u64;\n"
        b"    do_sub(sh)\n"
        b"}\n"
        b"machine main() -> u8 { _ = bad(-1030); 0 }\n"
    )
    return (
        [
            ("signed-i64-range-and-arithmetic",
             encode([("app", 0)], [], [(0, pos)], 0, b"main", paths=["main.omg"])[0], 42),
        ],
        [
            ("signed-i64-add-unbounded-refused",
             encode([("app", 0)], [], [(0, neg_add_unbounded)], 0, b"main", paths=["main.omg"])[0], 2),
            ("signed-i64-sub-unbounded-refused",
             encode([("app", 0)], [], [(0, neg_sub_unbounded)], 0, b"main", paths=["main.omg"])[0], 2),
            ("signed-i64-cast-maybe-negative-refused",
             encode([("app", 0)], [], [(0, neg_cast_maybe_neg)], 0, b"main", paths=["main.omg"])[0], 2),
            ("signed-i64-entry-off-by-one-refused",
             encode([("app", 0)], [], [(0, neg_entry_off_by_one)], 0, b"main", paths=["main.omg"])[0], 2),
            ("signed-i64-sub-shift-off-by-one-refused",
             encode([("app", 0)], [], [(0, neg_sub_shift_off_by_one)], 0, b"main", paths=["main.omg"])[0], 2),
        ],
    )


def dynamic_indexed_field_and_wrapping_shift_cases():
    pos_proj = b"""
data Inner [copy] {
    tag: u8;
    val: u64;
}
data Token [copy] {
    kind: u16;
    start: u64;
    inner: Inner;
}
data Stream [copy] {
    tokens: [Token; 8];
    count: u64;
}

machine push_tok(s: @mutable Stream, kind: u16, start: u64, tag: u8) -> bool
requires s.count < 7, start < 1000 terminates? {
    let next: u64 = s.count + 1;
    s.tokens[next].kind = kind;
    s.tokens[next].start = start;
    s.tokens[next].inner.tag = tag;
    s.tokens[next].inner.val = (s.tokens[0].start & 255) + start;
    s.count = next;
    true
}

machine patch_at(s: @mutable Stream, idx: u64, kind: u16) terminates? {
    match idx < 8 {
        true -> { s.tokens[idx].kind = kind; },
        _ -> {}
    };
}

machine main() -> u8 terminates? {
    mutable s: Stream;
    s.count = 0;
    s.tokens[0].start = 100;
    s.tokens[0].kind = 7;
    transition s.count < 7 {
        true -> step1(@mutable s),
        _ -> 1
    }
    machine step1(s: @mutable Stream) -> u8
    requires s.count < 7 terminates? {
        let ok1: bool = push_tok(s, 11, 20, 3);
        transition s.count < 7 {
            true -> step2(s, ok1),
            _ -> 1
        }
    }
    machine step2(s: @mutable Stream, ok1: bool) -> u8
    requires s.count < 7 terminates? {
        let ok2: bool = push_tok(s, 22, 30, 9);
        patch_at(s, 2, 55);
        transition ok1 && ok2 && s.count == 2 &&
            s.tokens[1].kind == 11 && s.tokens[1].start == 20 &&
            s.tokens[1].inner.tag == 3 && s.tokens[1].inner.val == 120 &&
            s.tokens[2].kind == 55 && s.tokens[2].inner.tag == 9 &&
            s.tokens[2].inner.val == 130 {
            true -> 42,
            _ -> 1
        }
    }
}
"""
    policy_core = b"public domain<T> T::Wrapping; public domain<T> T::Trapping;\n"
    def wrap_pkg(src):
        units = [(0, src), (1, policy_core)]
        paths = ["main.omg", "numeric/numeric_policy.omg"]
        return encode([("app", 0), ("omega", 1)], [], units, 0, b"main", paths=paths)[0]

    pos_wrap = wrap_pkg(b"""
use {omega}/language/core/numeric/numeric_policy.omg;

machine shl_u64(x: u64, k: u64) -> u64 terminates? {
    let xw: u64 in |numeric_policy|::Wrapping = x as + |numeric_policy|::Wrapping;
    (xw << k) as - |numeric_policy|::Wrapping
}

machine shr_u8(x: u64, k: u8) -> u64 terminates? {
    let xw: u64 in |numeric_policy|::Wrapping = x as + |numeric_policy|::Wrapping;
    (xw >> k) as - |numeric_policy|::Wrapping
}

machine shl_i32(x: u64, k: i32) -> u64 terminates? {
    let xw: u64 in |numeric_policy|::Wrapping = x as + |numeric_policy|::Wrapping;
    (xw << k) as - |numeric_policy|::Wrapping
}

machine shl_anon(x: u64) -> u64 terminates? {
    let xw: u64 in |numeric_policy|::Wrapping = x as + |numeric_policy|::Wrapping;
    (xw << 3) as - |numeric_policy|::Wrapping
}

machine shr_wrap_count(x: u64, k: u64) -> u64 terminates? {
    let xw: u64 in |numeric_policy|::Wrapping = x as + |numeric_policy|::Wrapping;
    let kw: u64 in |numeric_policy|::Wrapping = k as + |numeric_policy|::Wrapping;
    (xw >> kw) as - |numeric_policy|::Wrapping
}

machine main() -> u8 terminates? {
    let a: u64 = shl_u64(1u64, 65u64);
    let b: u64 = shr_u8(9223372036854775808u64, 63u8);
    let c: u64 = shl_i32(1u64, -1i32);
    let d: u64 = shl_anon(5u64);
    let e: u64 = shr_wrap_count(32u64, 66u64);
    transition a == 2u64 && b == 1u64 && c == 9223372036854775808u64 && d == 40u64 && e == 8u64 {
        true -> 42,
        _ -> 1
    }
}
""")
    neg_oob = b"""
data Token [copy] { kind: u16; }
data Stream [copy] { tokens: [Token; 8]; }
machine f(s: @mutable Stream, idx: u64)
requires idx <= 8 terminates? {
    s.tokens[idx].kind = 1;
}
machine main() -> u8 terminates? {
    mutable s: Stream;
    f(@mutable s, 0);
    42
}
"""
    neg_imm = b"""
data Token [copy] { kind: u16; }
data Stream [copy] { tokens: [Token; 8]; }
machine f(s: @Stream, idx: u64)
requires idx < 8 terminates? {
    s.tokens[idx].kind = 1;
}
machine main() -> u8 terminates? {
    mutable s: Stream;
    f(@s, 0);
    42
}
"""
    neg_rhs_overlap = b"""
data Token [copy] { kind: u16; }
data Stream [copy] { tokens: [Token; 8]; }
machine bump(s: @mutable Stream) -> u16 terminates? {
    s.tokens[0].kind = 9;
    9
}
machine f(s: @mutable Stream, idx: u64)
requires idx < 8 terminates? {
    s.tokens[idx].kind = bump(s);
}
machine main() -> u8 terminates? {
    mutable s: Stream;
    f(@mutable s, 1);
    42
}
"""
    neg_plain_left = wrap_pkg(b"""
use {omega}/language/core/numeric/numeric_policy.omg;
machine main() -> u8 terminates? {
    let r: u64 in |numeric_policy|::Wrapping = 1u64 << 2u64;
    let v: u64 = r as - |numeric_policy|::Wrapping;
    match v == 4u64 { true -> 42, _ -> 1 }
}
""")
    neg_bool_count = wrap_pkg(b"""
use {omega}/language/core/numeric/numeric_policy.omg;
machine main() -> u8 terminates? {
    let xw: u64 in |numeric_policy|::Wrapping = 1u64 as + |numeric_policy|::Wrapping;
    let r: u64 in |numeric_policy|::Wrapping = xw << true;
    let v: u64 = r as - |numeric_policy|::Wrapping;
    match v == 1u64 { true -> 42, _ -> 1 }
}
""")
    return (
        [
            ("dynamic-indexed-field-places",
             encode([("app", 0)], [], [(0, pos_proj)], 0, b"main", paths=["main.omg"])[0], 42),
            ("wrapping-domain-shifts", pos_wrap, 42),
        ],
        [
            ("dynamic-indexed-field-oob-refused",
             encode([("app", 0)], [], [(0, neg_oob)], 0, b"main", paths=["main.omg"])[0], 2),
            ("dynamic-indexed-field-immutable-refused",
             encode([("app", 0)], [], [(0, neg_imm)], 0, b"main", paths=["main.omg"])[0], 1),
            ("dynamic-indexed-field-rhs-mut-overlap-refused",
             encode([("app", 0)], [], [(0, neg_rhs_overlap)], 0, b"main", paths=["main.omg"])[0], 2),
            ("wrapping-shift-plain-left-rejected", neg_plain_left, 1),
            ("wrapping-shift-bool-count-rejected", neg_bool_count, 1),
        ],
    )


def const_quoted_bytes_and_packed_simd_cases():
    pos_const_and_simd = rb"""
const TBL: [u8; 16] = "\x00\x01\x02\x0a\x0d\x09\x20AZaz09_\"\\";
const SPLAT_CASE: [u8; 16] = [32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32];
const SPLAT_A: [u8; 16] = [97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97];
const SPLAT_SPAN: [u8; 16] = [25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25];

asm machine apply_vpor(vlow: @mutable [u8; 16], local_tbl: @[u8; 16], vcase: @[u8; 16]) {
    vpor $vlow, $local_tbl, $vcase;
    ret;
}
asm machine apply_vpsubb(aoff: @mutable [u8; 16], vlow: @[u8; 16], va: @[u8; 16]) {
    vpsubb $aoff, $vlow, $va;
    ret;
}
asm machine apply_vpminub(amin: @mutable [u8; 16], aoff: @[u8; 16], vspan: @[u8; 16]) {
    vpminub $amin, $aoff, $vspan;
    ret;
}
asm machine apply_vpmaxub(amax: @mutable [u8; 16], aoff: @[u8; 16], vspan: @[u8; 16]) {
    vpmaxub $amax, $aoff, $vspan;
    ret;
}
asm machine apply_vpcmpeqb(is_a: @mutable [u8; 16], amin: @[u8; 16], aoff: @[u8; 16]) {
    vpcmpeqb $is_a, $amin, $aoff;
    ret;
}
asm machine apply_vpxor(xored: @mutable [u8; 16], local_tbl: @[u8; 16], vcase: @[u8; 16]) {
    vpxor $xored, $local_tbl, $vcase;
    ret;
}
asm machine apply_vpand(anded: @mutable [u8; 16], local_tbl: @[u8; 16], vcase: @[u8; 16]) {
    vpand $anded, $local_tbl, $vcase;
    ret;
}
asm machine apply_vpmovmskb(m: @mutable [u32; 1], is_a: @[u8; 16]) {
    vpmovmskb $m, $is_a;
    ret;
}

machine main() -> u8 terminates? {
    let local_tbl: [u8; 16] = TBL;
    let vcase: [u8; 16] = SPLAT_CASE;
    let va: [u8; 16] = SPLAT_A;
    let vspan: [u8; 16] = SPLAT_SPAN;
    mutable vlow: [u8; 16];
    mutable aoff: [u8; 16];
    mutable amin: [u8; 16];
    mutable amax: [u8; 16];
    mutable is_a: [u8; 16];
    mutable xored: [u8; 16];
    mutable anded: [u8; 16];
    mutable m: [u32; 1];
    apply_vpor(@mutable vlow, @local_tbl, @vcase);
    apply_vpsubb(@mutable aoff, @vlow, @va);
    apply_vpminub(@mutable amin, @aoff, @vspan);
    apply_vpmaxub(@mutable amax, @aoff, @vspan);
    apply_vpcmpeqb(@mutable is_a, @amin, @aoff);
    apply_vpxor(@mutable xored, @local_tbl, @vcase);
    apply_vpand(@mutable anded, @local_tbl, @vcase);
    apply_vpmovmskb(@mutable m, @is_a);
    // Lanes 7('A'), 8('Z'), 9('a'), 10('z') are ASCII letters -> bits 7,8,9,10 = 0x0780 = 1920.
    // TBL[0] == 0, TBL[3] == 10, TBL[14] == 34('"'), TBL[15] == 92('\\').
    // aoff[0] = (0 | 32) - 97 = 32 - 97 = 191 (mod 256); amin[0] = 25; amax[0] = 191.
    // xored[7] = 65 ^ 32 = 97; anded[6] = 32 & 32 = 32; anded[7] = 65 & 32 = 0.
    transition TBL[0] == 0 && TBL[3] == 10 && TBL[14] == 34 && TBL[15] == 92 &&
        m[0] == 1920u32 && aoff[0] == 191 && amin[0] == 25 && amax[0] == 191 &&
        xored[7] == 97 && anded[6] == 32 && anded[7] == 0 {
        true -> 42,
        _ -> 1
    }
}
"""
    neg_const_len = b"""
const BAD: [u8; 4] = "abc";
machine main() -> u8 terminates? { BAD[0] }
"""
    neg_const_non_u8 = b"""
const BAD: [u16; 3] = "abc";
machine main() -> u8 terminates? { 42 }
"""
    neg_simd_arity = b"""
asm machine apply_vpor(out: @mutable [u8; 16], a: @[u8; 16]) {
    vpor $out, $a;
    ret;
}

machine main() -> u8 terminates? {
    let a: [u8; 16] = "0123456789abcdef";
    mutable out: [u8; 16];
    apply_vpor(@mutable out, @a);
    out[0]
}
"""
    neg_simd_lanes = b"""
asm machine apply_vpor(out: @mutable [u8; 8], a: @[u8; 8], b: @[u8; 8]) {
    vpor $out, $a, $b;
    ret;
}

machine main() -> u8 terminates? {
    let a: [u8; 8] = "01234567";
    let b: [u8; 8] = "abcdef01";
    mutable out: [u8; 8];
    apply_vpor(@mutable out, @a, @b);
    out[0]
}
"""
    return (
        [
            ("const-quoted-bytes-and-packed-simd",
             encode([("app", 0)], [], [(0, pos_const_and_simd)], 0, b"main", paths=["main.omg"])[0], 42),
        ],
        [
            ("const-quoted-bytes-wrong-length-refused",
             encode([("app", 0)], [], [(0, neg_const_len)], 0, b"main", paths=["main.omg"])[0], 1),
            ("const-quoted-bytes-non-u8-refused",
             encode([("app", 0)], [], [(0, neg_const_non_u8)], 0, b"main", paths=["main.omg"])[0], 2),
            ("packed-simd-wrong-arity-refused",
             encode([("app", 0)], [], [(0, neg_simd_arity)], 0, b"main", paths=["main.omg"])[0], 1),
            ("packed-simd-wrong-lane-count-refused",
             encode([("app", 0)], [], [(0, neg_simd_lanes)], 0, b"main", paths=["main.omg"])[0], 1),
        ],
    )


def subword_bounded_add_and_mul_cases():
    pos = b"""
const UW_BASE: u8 = 16;
const IW_BASE: u8 = 128;

machine suf2(b0: u8, b1: u8) -> u8 terminates? {
    let ok_d: bool = b1 >= 49 && b1 <= 57;
    let w: u8 = match ok_d { true -> b1 - 48, _ -> 0 };
    transition {
        b0 == 117 && ok_d -> (UW_BASE + w),
        b0 == 105 && ok_d -> (IW_BASE + w),
        _ -> 0
    }
}

machine suf3(b0: u8, b1: u8, b2: u8) -> u8 terminates? {
    let ok_d: bool = b1 >= 49 && b1 <= 54 && b2 >= 48 && b2 <= 57;
    let w: u8 = match ok_d { true -> (b1 - 48) * 10 + (b2 - 48), _ -> 0 };
    transition {
        b0 == 117 && ok_d && w >= 10 && w <= 64 -> (UW_BASE + w),
        b0 == 105 && ok_d && w >= 10 && w <= 64 -> (IW_BASE + w),
        _ -> 0
    }
}

machine scaled_u8(a: u8, b: u8) -> u8
requires a <= 15, b <= 16 terminates? {
    let p: u8 = a * b;
    p + 15
}

machine main() -> u8 terminates? {
    let r1: u8 = suf2(117, 57);
    let r2: u8 = suf2(105, 57);
    let r3: u8 = suf3(117, 54, 52);
    let r4: u8 = suf3(105, 50, 52);
    let r5: u8 = scaled_u8(15, 16);
    transition r1 == 25 && r2 == 137 && r3 == 80 && r4 == 152 && r5 == 255 {
        true -> 42,
        _ -> 1
    }
}
"""
    neg_const_add_ovf = b"""
const BASE: u8 = 200;
machine f(w: u8) -> u8
requires w <= 56 terminates? {
    BASE + w
}
machine main() -> u8 terminates? { f(0) }
"""
    neg_two_add_ovf = b"""
machine f(a: u8, b: u8) -> u8
requires a <= 128, b <= 128 terminates? {
    a + b
}
machine main() -> u8 terminates? { f(0, 0) }
"""
    neg_mul_ovf = b"""
machine f(a: u8) -> u8
requires a <= 26 terminates? {
    a * 10
}
machine main() -> u8 terminates? { f(0) }
"""
    neg_mul_add_ovf = b"""
machine f(a: u8, b: u8) -> u8
requires a <= 25, b <= 6 terminates? {
    a * 10 + b
}
machine main() -> u8 terminates? { f(0, 0) }
"""
    return (
        [
            ("subword-bounded-add-and-mul",
             encode([("app", 0)], [], [(0, pos)], 0, b"main", paths=["main.omg"])[0], 42),
        ],
        [
            ("subword-const-add-overflow-refused",
             encode([("app", 0)], [], [(0, neg_const_add_ovf)], 0, b"main", paths=["main.omg"])[0], 2),
            ("subword-two-add-overflow-refused",
             encode([("app", 0)], [], [(0, neg_two_add_ovf)], 0, b"main", paths=["main.omg"])[0], 2),
            ("subword-mul-overflow-refused",
             encode([("app", 0)], [], [(0, neg_mul_ovf)], 0, b"main", paths=["main.omg"])[0], 2),
            ("subword-mul-add-overflow-refused",
             encode([("app", 0)], [], [(0, neg_mul_add_ovf)], 0, b"main", paths=["main.omg"])[0], 2),
        ],
    )


def wide_scaled_radix_accumulate_cases():
    pos_src = rb"""
machine acc_radix(acc: u64, radix: u64, d: u64) -> u64 terminates? {
    transition {
        radix == 16 && d < 16 && acc <= 1152921504606846975 -> acc * 16 + d,
        radix == 10 && d < 10 && acc < 1844674407370955161 -> acc * 10 + d,
        radix == 10 && acc == 1844674407370955161 && d <= 5 -> d + acc * 10,
        radix == 8 && d < 8 && acc <= 2305843009213693951 -> acc * 8 + d,
        radix == 2 && d < 2 && acc <= 9223372036854775807 -> acc * 2 + d,
        _ -> 0
    }
}

machine acc_u32_max(acc: u32, d: u32) -> u32 terminates? {
    transition acc == 429496729 && d <= 5 {
        true -> acc * 10 + d,
        _ -> 0
    }
}

machine main() -> u8 terminates? {
    let h: u64 = acc_radix(1152921504606846975, 16, 15);
    let d1: u64 = acc_radix(1844674407370955160, 10, 9);
    let d2: u64 = acc_radix(1844674407370955161, 10, 5);
    let o: u64 = acc_radix(2305843009213693951, 8, 7);
    let b: u64 = acc_radix(9223372036854775807, 2, 1);
    let w: u32 = acc_u32_max(429496729, 5);
    transition h == 18446744073709551615 &&
        d1 == 18446744073709551609 &&
        d2 == 18446744073709551615 &&
        o == 18446744073709551615 &&
        b == 18446744073709551615 &&
        w == 4294967295 {
        true -> 42,
        _ -> 1
    }
}
"""
    neg_dec_ovf = rb"""
machine bad(acc: u64, d: u64) -> u64 terminates? {
    transition acc == 1844674407370955161 && d <= 6 {
        true -> acc * 10 + d,
        _ -> 0
    }
}
machine main() -> u8 terminates? { let _: u64 = bad(1844674407370955161, 6); 0 }
"""
    neg_hex_ovf = rb"""
machine bad(acc: u64, d: u64) -> u64 terminates? {
    transition acc <= 1152921504606846976 && d < 16 {
        true -> acc * 16 + d,
        _ -> 0
    }
}
machine main() -> u8 terminates? { let _: u64 = bad(1152921504606846976, 0); 0 }
"""
    neg_digit_ovf = rb"""
machine bad(acc: u64, d: u64) -> u64 terminates? {
    transition acc <= 1152921504606846975 && d <= 16 {
        true -> acc * 16 + d,
        _ -> 0
    }
}
machine main() -> u8 terminates? { let _: u64 = bad(1152921504606846975, 16); 0 }
"""
    neg_mul_ovf = rb"""
machine bad(acc: u64) -> u64 terminates? {
    transition acc <= 1844674407370955162 {
        true -> acc * 10,
        _ -> 0
    }
}
machine main() -> u8 terminates? { let _: u64 = bad(1844674407370955162); 0 }
"""
    return (
        [
            ("wide-scaled-radix-accumulate",
             encode([("app", 0)], [], [(0, pos_src)], 0, b"main", paths=["main.omg"])[0], 42),
        ],
        [
            ("wide-scaled-radix-dec-overflow-refused",
             encode([("app", 0)], [], [(0, neg_dec_ovf)], 0, b"main", paths=["main.omg"])[0], 2),
            ("wide-scaled-radix-hex-overflow-refused",
             encode([("app", 0)], [], [(0, neg_hex_ovf)], 0, b"main", paths=["main.omg"])[0], 2),
            ("wide-scaled-radix-digit-overflow-refused",
             encode([("app", 0)], [], [(0, neg_digit_ovf)], 0, b"main", paths=["main.omg"])[0], 2),
            ("wide-scaled-mul-overflow-refused",
             encode([("app", 0)], [], [(0, neg_mul_ovf)], 0, b"main", paths=["main.omg"])[0], 2),
        ],
    )


def asm_demand_and_transitive_slice_term_cases():
    num_policy = rb"""
use numeric/integer.omg;
public domain<T> T::Wrapping requires |integer|::is_fixed_width_integer::<T>();
"""
    num_int = rb"""
public data Carrier [copy] { integer: bool; fixed_width: bool; }
public machine carrier<T>() -> Carrier { Carrier { integer: false, fixed_width: false } }
public machine is_fixed_width_integer<T>() -> bool
ensures result == (carrier::<T>().integer && carrier::<T>().fixed_width)
{ carrier::<T>().integer && carrier::<T>().fixed_width }
public machine trailing_zeros_u32(value: u32) -> u32 reaches none;
"""
    pos_src = rb"""
use {omega}/language/core/numeric/numeric_policy.omg;
use {omega}/language/core/numeric/integer.omg as int_ops;

machine is_non_decimal(src: @[u8], start: u64, end: u64) -> bool terminates? {
    transition start < 1000000000 && start + 1 < end && end <= src.length {
        true -> chk(src, start),
        _ -> false
    }
    machine chk(src: @[u8], start: u64) -> bool
    requires start < 1000000000, start + 1 < src.length terminates? {
        let b0: u8 = src[start];
        let b1: u8 = src[start + 1];
        b0 == 48 && (b1 == 120 || b1 == 98 || b1 == 111)
    }
}

machine is_non_decimal_strict_end(src: @[u8], start: u64, end: u64) -> bool terminates? {
    transition start < 1000000000 && start + 1 <= end && end < src.length {
        true -> chk(src, start),
        _ -> false
    }
    machine chk(src: @[u8], start: u64) -> bool
    requires start < 1000000000, start + 1 < src.length terminates? {
        src[start] == 48 && src[start + 1] == 120
    }
}

asm machine apply_vpcmpeqb(eq: @mutable [u8; 16], a: @[u8; 16], b: @[u8; 16]) {
    vpcmpeqb $eq, $a, $b;
    ret;
}
asm machine apply_vpmovmskb(mask: @mutable [u32; 1], eq: @[u8; 16]) {
    vpmovmskb $mask, $eq;
    ret;
}

machine simd_probe() -> u32 terminates? {
    let a: [u8; 16] = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16];
    let b: [u8; 16] = [0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
    mutable eq: [u8; 16];
    mutable mask: [u32; 1];
    apply_vpcmpeqb(@mutable eq, @a, @b);
    apply_vpmovmskb(@mutable mask, @eq);
    |int_ops|::trailing_zeros_u32(mask[0])
}

machine main() -> u8 terminates? {
    let ok1: bool = is_non_decimal("0x10", 0, 4);
    let ok2: bool = !is_non_decimal("10", 0, 2);
    let ok3: bool = is_non_decimal_strict_end("0x10", 0, 2);
    let tz: u32 = simd_probe();
    transition ok1 && ok2 && ok3 && tz == 2u32 {
        true -> 42,
        _ -> 1
    }
}
"""
    neg_both_incl = rb"""
machine bad(src: @[u8], start: u64, end: u64) -> bool terminates? {
    transition start < 1000000000 && start + 1 <= end && end <= src.length {
        true -> chk(src, start),
        _ -> false
    }
    machine chk(src: @[u8], start: u64) -> bool
    requires start < 1000000000, start + 1 < src.length terminates? {
        src[start + 1] == 120
    }
}
machine main() -> u8 terminates? { let _: bool = bad("0x", 0, 2); 0 }
"""
    neg_missing_upper = rb"""
machine bad(src: @[u8], start: u64, end: u64) -> bool terminates? {
    transition start < 1000000000 && start + 1 < end {
        true -> chk(src, start),
        _ -> false
    }
    machine chk(src: @[u8], start: u64) -> bool
    requires start < 1000000000, start + 1 < src.length terminates? {
        src[start + 1] == 120
    }
}
machine main() -> u8 terminates? { let _: bool = bad("0x", 0, 2); 0 }
"""
    neg_wrong_var = rb"""
machine bad(src: @[u8], start: u64, end: u64, other: u64) -> bool terminates? {
    transition start < 1000000000 && start + 1 < end && other <= src.length {
        true -> chk(src, start),
        _ -> false
    }
    machine chk(src: @[u8], start: u64) -> bool
    requires start < 1000000000, start + 1 < src.length terminates? {
        src[start + 1] == 120
    }
}
machine main() -> u8 terminates? { let _: bool = bad("0x", 0, 2, 2); 0 }
"""
    pos_packet = encode(
        [("omega", 1), ("app", 0)],
        [(1, 0, "omega")],
        [(0, num_policy), (0, num_int), (1, pos_src)],
        2, b"main",
        paths=["numeric/numeric_policy.omg", "numeric/integer.omg", "main.omg"],
    )[0]
    return (
        [("asm-demand-and-transitive-slice-term", pos_packet, 42)],
        [
            ("transitive-slice-term-both-inclusive-refused",
             encode([("app", 0)], [], [(0, neg_both_incl)], 0, b"main", paths=["main.omg"])[0], 2),
            ("transitive-slice-term-missing-upper-refused",
             encode([("app", 0)], [], [(0, neg_missing_upper)], 0, b"main", paths=["main.omg"])[0], 2),
            ("transitive-slice-term-wrong-var-refused",
             encode([("app", 0)], [], [(0, neg_wrong_var)], 0, b"main", paths=["main.omg"])[0], 2),
        ],
    )


def offset_index_at_length_cases():
    pos_src = rb"""
machine kw(src: @[u8], start: u64, b0: u8, b1: u8) -> u8
requires start < 1000000000 terminates? {
    transition b0 {
        97 -> match b1 == 115 && start + 3 <= src.length && src[start + 2] == 109 { true -> 1, _ -> 0 },
        100 -> match b1 == 97 && start + 4 <= src.length && src[start + 2] == 116 && src[start + 3] == 97 { true -> 2, _ -> 0 },
        _ -> 0
    }
}

machine bare_and_strict(src: @[u8], start: u64) -> bool
requires start < 1000000000 terminates? {
    let ok0: bool = start + 1 <= src.length && src[start] == 100;
    let ok3: bool = start + 3 < src.length && src[start + 3] == 97;
    ok0 && ok3
}

machine main() -> u8 terminates? {
    let k1: u8 = kw("asm", 0, 97, 115);
    let k2: u8 = kw("data!", 0, 100, 97);
    let k3: u8 = kw("da", 0, 100, 97);
    let bs: bool = bare_and_strict("data!", 0);
    transition k1 == 1 && k2 == 2 && k3 == 0 && bs {
        true -> 42,
        _ -> 1
    }
}
"""
    neg_eq_incl = rb"""
machine bad(src: @[u8], start: u64) -> bool
requires start < 1000000000 terminates? {
    start + 3 <= src.length && src[start + 3] == 97
}
machine main() -> u8 terminates? { let _: bool = bad("data", 0); 0 }
"""
    neg_zero_incl = rb"""
machine bad(src: @[u8], start: u64) -> bool
requires start < 1000000000 terminates? {
    start + 0 <= src.length && src[start] == 97
}
machine main() -> u8 terminates? { let _: bool = bad("a", 0); 0 }
"""
    neg_past_strict = rb"""
machine bad(src: @[u8], start: u64) -> bool
requires start < 1000000000 terminates? {
    start + 3 < src.length && src[start + 4] == 97
}
machine main() -> u8 terminates? { let _: bool = bad("data!", 0); 0 }
"""
    neg_wrong_base = rb"""
machine bad(src: @[u8], start: u64, other: u64) -> bool
requires start < 1000000000, other < 1000000000 terminates? {
    other + 3 <= src.length && src[start + 2] == 97
}
machine main() -> u8 terminates? { let _: bool = bad("data", 0, 0); 0 }
"""
    return (
        [
            ("offset-index-at-length",
             encode([("app", 0)], [], [(0, pos_src)], 0, b"main", paths=["main.omg"])[0], 42),
        ],
        [
            ("offset-index-at-length-equal-incl-refused",
             encode([("app", 0)], [], [(0, neg_eq_incl)], 0, b"main", paths=["main.omg"])[0], 2),
            ("offset-index-at-length-zero-incl-refused",
             encode([("app", 0)], [], [(0, neg_zero_incl)], 0, b"main", paths=["main.omg"])[0], 2),
            ("offset-index-at-length-past-strict-refused",
             encode([("app", 0)], [], [(0, neg_past_strict)], 0, b"main", paths=["main.omg"])[0], 2),
            ("offset-index-at-length-wrong-base-refused",
             encode([("app", 0)], [], [(0, neg_wrong_base)], 0, b"main", paths=["main.omg"])[0], 2),
        ],
    )


def local_fixed_subrange_indexing_cases():
    pos_src = rb"""
machine load_window(src: @[u8], idx: u64, k: u64) -> u8
requires idx < 1000000000, idx + 16 <= src.length, k < 16 terminates? {
    let s: @[u8] = @src[idx..idx + 16];
    let vc: [u8; 16] = [
        s[0], s[1], s[2], s[3], s[4], s[5], s[6], s[7],
        s[8], s[9], s[10], s[11], s[12], s[13], s[14], s[15]
    ];
    let dyn: u8 = s[k];
    transition vc[0] == 65 && vc[15] == 80 && dyn == 68 && s.length == 16 {
        true -> 42,
        _ -> 1
    }
}

machine main() -> u8 terminates? {
    load_window("..ABCDEFGHIJKLMNOP..", 2, 3)
}
"""
    neg_oob_lit = rb"""
machine bad(src: @[u8], idx: u64) -> u8
requires idx < 1000000000, idx + 16 <= src.length terminates? {
    let s: @[u8] = @src[idx..idx + 16];
    s[16]
}
machine main() -> u8 terminates? { bad("0123456789abcdef", 0) }
"""
    neg_oob_dyn = rb"""
machine bad(src: @[u8], idx: u64, k: u64) -> u8
requires idx < 1000000000, idx + 16 <= src.length, k <= 16 terminates? {
    let s: @[u8] = @src[idx..idx + 16];
    s[k]
}
machine main() -> u8 terminates? { bad("0123456789abcdef", 0, 0) }
"""
    neg_empty = rb"""
machine bad(src: @[u8], idx: u64) -> u8
requires idx <= src.length terminates? {
    let s: @[u8] = @src[idx..idx];
    s[0]
}
machine main() -> u8 terminates? { bad("a", 0) }
"""
    neg_mismatch = rb"""
machine bad(src: @[u8], idx: u64, end: u64) -> u8
requires idx <= end, end <= src.length terminates? {
    let s: @[u8] = @src[idx..end];
    s[0]
}
machine main() -> u8 terminates? { bad("ab", 0, 2) }
"""
    return (
        [
            ("local-fixed-subrange-indexing",
             encode([("app", 0)], [], [(0, pos_src)], 0, b"main", paths=["main.omg"])[0], 42),
        ],
        [
            ("local-fixed-subrange-oob-literal-refused",
             encode([("app", 0)], [], [(0, neg_oob_lit)], 0, b"main", paths=["main.omg"])[0], 2),
            ("local-fixed-subrange-oob-dynamic-refused",
             encode([("app", 0)], [], [(0, neg_oob_dyn)], 0, b"main", paths=["main.omg"])[0], 2),
            ("local-fixed-subrange-empty-read-refused",
             encode([("app", 0)], [], [(0, neg_empty)], 0, b"main", paths=["main.omg"])[0], 2),
            ("local-fixed-subrange-mismatched-base-refused",
             encode([("app", 0)], [], [(0, neg_mismatch)], 0, b"main", paths=["main.omg"])[0], 2),
        ],
    )


def offset_sum_reassociation_and_order_cases():
    pos_src = rb"""
machine finish(src: @[u8], start: u64, end: u64) -> u64
requires start < end, end <= src.length terminates? {
    end - start
}

machine pair_end(src: @[u8], start: u64, end: u64) -> u64
requires start <= end, end <= src.length terminates? {
    end - start
}

machine scan_blocks(src: @[u8], start: u64, idx: u64, off: u64) -> u64
requires start < idx, idx < 1000, idx + 16 <= src.length, off < 16 terminates? {
    transition {
        idx + 16 < 1000 && idx + 32 <= src.length -> scan_blocks(src, start, idx + 16, off),
        idx + off <= src.length -> finish(src, start, idx + off),
        _ -> finish(src, start, idx)
    }
}

machine scan_pair(src: @[u8], start: u64, idx: u64) -> u64
requires start <= idx, idx < 1000, idx < src.length terminates? {
    transition idx + 1 < src.length {
        true -> pair_end(src, start, idx + 2),
        _ -> pair_end(src, start, idx + 1)
    }
}

machine main() -> u8 terminates? {
    let r1: u64 = scan_blocks("0123456789abcdef0123456789abcdef0123456789", 0, 1, 3);
    let r2: u64 = scan_pair("0123456789abcdef0123456789abcdef0123456789", 2, 5);
    transition r1 == 20 && r2 == 5 {
        true -> 42,
        _ -> 1
    }
}
"""
    neg_short_guard = rb"""
machine step(src: @[u8], idx: u64) -> u64
requires idx < 1000, idx + 16 <= src.length terminates? {
    transition idx + 16 < 1000 && idx + 31 <= src.length {
        true -> step(src, idx + 16),
        _ -> idx
    }
}
machine main() -> u8 terminates? {
    let _r: u64 = step("0123456789abcdef0123456789abcdef", 0);
    42
}
"""
    neg_ceiling_off = rb"""
machine step(src: @[u8], idx: u64) -> u64
requires idx < 1000, idx + 16 <= src.length terminates? {
    transition idx + 15 < 1000 && idx + 32 <= src.length {
        true -> step(src, idx + 16),
        _ -> idx
    }
}
machine main() -> u8 terminates? {
    let _r: u64 = step("0123456789abcdef0123456789abcdef", 0);
    42
}
"""
    neg_strict_zero_off = rb"""
machine need_strict(start: u64, end: u64) -> u64
requires start < end terminates? { end - start }

machine bad(start: u64, idx: u64, off: u64) -> u64
requires start <= idx, idx < 1000, off < 16 terminates? {
    need_strict(start, idx + off)
}
machine main() -> u8 terminates? {
    let _r: u64 = bad(1, 1, 0);
    42
}
"""
    neg_plus_two_past = rb"""
machine need_incl(src: @[u8], end: u64) -> u64
requires end <= src.length terminates? { end }

machine bad(src: @[u8], idx: u64) -> u64
requires idx < 1000, idx < src.length terminates? {
    transition idx + 1 < src.length {
        true -> need_incl(src, idx + 3),
        _ -> 0
    }
}
machine main() -> u8 terminates? {
    let _r: u64 = bad("abcd", 0);
    42
}
"""
    return (
        [
            ("offset-sum-reassociation-and-order",
             encode([("app", 0)], [], [(0, pos_src)], 0, b"main", paths=["main.omg"])[0], 42),
        ],
        [
            ("offset-sum-reassoc-short-guard-refused",
             encode([("app", 0)], [], [(0, neg_short_guard)], 0, b"main", paths=["main.omg"])[0], 2),
            ("offset-sum-guard-ceiling-off-by-one-refused",
             encode([("app", 0)], [], [(0, neg_ceiling_off)], 0, b"main", paths=["main.omg"])[0], 2),
            ("offset-sum-strict-from-incl-zero-refused",
             encode([("app", 0)], [], [(0, neg_strict_zero_off)], 0, b"main", paths=["main.omg"])[0], 2),
            ("offset-guard-plus-two-past-strict-refused",
             encode([("app", 0)], [], [(0, neg_plus_two_past)], 0, b"main", paths=["main.omg"])[0], 2),
        ],
    )


def sub_add_cancellation_and_guard_headroom_cases():
    pos_src = rb"""
machine check_span(src: @[u8], start: u64, len: u64) -> u8
requires len >= 2, start + 2 <= src.length, start + len <= src.length terminates? {
    let b0: u8 = src[start];
    let b1: u8 = src[start + 1];
    transition b0 == 97 && b1 == 98 { true -> 20, _ -> 0 }
}

machine emit_span(src: @[u8], start: u64, end: u64) -> u8
requires start < end, end <= src.length terminates? {
    let len: u64 = end - start;
    match len >= 2 && len <= 10 {
        true -> check_span(src, start, len),
        _ -> 0
    }
}

machine pair_end(src: @[u8], start: u64, end: u64) -> u8
requires start <= end, end <= src.length terminates? {
    transition end - start == 3 { true -> 22, _ -> 0 }
}

machine scan_pair_unbounded(src: @[u8], start: u64, idx: u64) -> u8
requires start <= idx, idx < src.length terminates? {
    transition idx + 1 < src.length {
        true -> pair_end(src, start, idx + 2),
        _ -> 0
    }
}

machine main() -> u8 terminates? {
    let a: u8 = emit_span("abcdef", 0, 4);
    let b: u8 = scan_pair_unbounded("abcdef", 1, 2);
    transition a == 20 && b == 22 { true -> 42, _ -> 1 }
}
"""
    neg_wrong_base = rb"""
machine need_span(src: @[u8], start: u64, len: u64) -> u8
requires start + len <= src.length terminates? { 42 }

machine bad(src: @[u8], start: u64, other: u64, end: u64) -> u8
requires other <= end, end <= src.length terminates? {
    let len: u64 = end - other;
    need_span(src, start, len)
}
machine main() -> u8 terminates? { bad("abcd", 2, 0, 3) }
"""
    neg_diff_small = rb"""
machine need_two(src: @[u8], start: u64) -> u8
requires start + 2 <= src.length terminates? { 42 }

machine bad(src: @[u8], start: u64, end: u64) -> u8
requires start < end, end <= src.length terminates? {
    let len: u64 = end - start;
    transition len >= 1 { true -> need_two(src, start), _ -> 0 }
}
machine main() -> u8 terminates? { bad("ab", 0, 2) }
"""
    neg_diff_strict = rb"""
machine need_strict_two(src: @[u8], start: u64) -> u8
requires start + 2 < src.length terminates? { 42 }

machine bad(src: @[u8], start: u64, end: u64) -> u8
requires start < end, end <= src.length terminates? {
    let len: u64 = end - start;
    transition len >= 2 { true -> need_strict_two(src, start), _ -> 0 }
}
machine main() -> u8 terminates? { bad("abc", 0, 2) }
"""
    neg_headroom_overflow = rb"""
machine bad(src: @[u8], idx: u64) -> u64
requires idx < src.length terminates? {
    transition idx + 1 < src.length {
        true -> idx + 3,
        _ -> 0
    }
}
machine main() -> u8 terminates? {
    let _r: u64 = bad("abcd", 0);
    42
}
"""
    return (
        [
            ("sub-add-cancellation-and-guard-headroom",
             encode([("app", 0)], [], [(0, pos_src)], 0, b"main", paths=["main.omg"])[0], 42),
        ],
        [
            ("sub-add-cancel-wrong-base-refused",
             encode([("app", 0)], [], [(0, neg_wrong_base)], 0, b"main", paths=["main.omg"])[0], 2),
            ("diff-guard-too-small-refused",
             encode([("app", 0)], [], [(0, neg_diff_small)], 0, b"main", paths=["main.omg"])[0], 2),
            ("diff-guard-strict-from-incl-refused",
             encode([("app", 0)], [], [(0, neg_diff_strict)], 0, b"main", paths=["main.omg"])[0], 2),
            ("guard-u64-headroom-too-large-refused",
             encode([("app", 0)], [], [(0, neg_headroom_overflow)], 0, b"main", paths=["main.omg"])[0], 2),
        ],
    )


def short_circuit_impure_left_cases():
    pos_src = rb"""
machine is_digit(b: u8) -> bool terminates? { b >= 48 && b <= 57 }
machine is_plain(src: @[u8], idx: u64) -> bool
requires idx < src.length terminates? { src[idx] != 120 }

machine next_is_digit(src: @[u8], idx: u64) -> u8
requires idx < src.length terminates? {
    transition src[idx] == 46 && is_plain(src, idx) && idx + 1 < src.length && is_digit(src[idx + 1]) {
        true -> 42,
        _ -> 1
    }
}

machine main() -> u8 terminates? {
    next_is_digit(".5", 0)
}
"""
    neg_volatile = rb"""
data Box { count: u64; }
machine clear_box(b: @mutable Box) -> bool terminates? { b.count = 0; true }

machine bad(b: @mutable Box) -> u8 terminates? {
    transition b.count > 0 && clear_box(b) && (b.count - 1) == 0 {
        true -> 42,
        _ -> 1
    }
}

machine main() -> u8 terminates? {
    mutable bx: Box;
    bx.count = 1;
    bad(@mutable bx)
}
"""
    neg_disjunction = rb"""
machine is_digit(b: u8) -> bool terminates? { b >= 48 && b <= 57 }
machine flag() -> bool terminates? { true }

machine bad(src: @[u8], idx: u64) -> u8
requires idx < src.length terminates? {
    transition (flag() || idx + 1 < src.length) && is_digit(src[idx + 1]) {
        true -> 42,
        _ -> 1
    }
}

machine main() -> u8 terminates? { bad(".5", 0) }
"""
    return (
        [
            ("short-circuit-impure-left-stable-conjunct",
             encode([("app", 0)], [], [(0, pos_src)], 0, b"main", paths=["main.omg"])[0], 42),
        ],
        [
            ("short-circuit-impure-left-volatile-refused",
             encode([("app", 0)], [], [(0, neg_volatile)], 0, b"main", paths=["main.omg"])[0], 2),
            ("short-circuit-impure-left-disjunction-refused",
             encode([("app", 0)], [], [(0, neg_disjunction)], 0, b"main", paths=["main.omg"])[0], 2),
        ],
    )


def impure_guard_call_bounds_cases():
    pos_src = rb"""
machine is_plain(src: @[u8], idx: u64) -> bool
requires idx < src.length terminates? { src[idx] != 120 }

machine take_end(src: @[u8], start: u64, end: u64) -> u8
requires start <= end, end <= src.length terminates? {
    transition end - start == 3 { true -> 42, _ -> 1 }
}

machine scan_exp(src: @[u8], start: u64, idx: u64) -> u8
requires start <= idx, idx < src.length terminates? {
    let c: u8 = src[idx];
    transition {
        (c == 101 || c == 69) && is_plain(src, idx) && idx + 1 < src.length && (src[idx + 1] == 43 || src[idx + 1] == 45) -> take_end(src, start, idx + 2),
        _ -> 1
    }
}

machine main() -> u8 terminates? {
    scan_exp("1e+5", 0, 1)
}
"""
    neg_vol_call = rb"""
data Box { count: u64; }
machine clear_box(b: @mutable Box) -> bool terminates? { b.count = 0; true }
machine need_pos(n: u64) -> u8 requires n >= 1 terminates? { 42 }

machine bad(b: @mutable Box) -> u8 terminates? {
    transition {
        b.count > 0 && clear_box(b) -> need_pos(b.count),
        _ -> 1
    }
}

machine main() -> u8 terminates? {
    mutable bx: Box;
    bx.count = 1;
    bad(@mutable bx)
}
"""
    neg_vol_slice = rb"""
data Box { idx: u64; }
machine bump(b: @mutable Box) -> bool terminates? { b.idx = 99; true }
machine need_idx(src: @[u8], i: u64) -> u8 requires i < src.length terminates? { src[i] }

machine bad(src: @[u8], b: @mutable Box) -> u8 terminates? {
    transition {
        b.idx < src.length && bump(b) -> need_idx(src, b.idx),
        _ -> 1
    }
}

machine main() -> u8 terminates? {
    mutable bx: Box;
    bx.idx = 0;
    bad("ab", @mutable bx)
}
"""
    return (
        [
            ("impure-guard-transition-call-bounds",
             encode([("app", 0)], [], [(0, pos_src)], 0, b"main", paths=["main.omg"])[0], 42),
        ],
        [
            ("impure-guard-volatile-call-bound-refused",
             encode([("app", 0)], [], [(0, neg_vol_call)], 0, b"main", paths=["main.omg"])[0], 2),
            ("impure-guard-volatile-slice-call-refused",
             encode([("app", 0)], [], [(0, neg_vol_slice)], 0, b"main", paths=["main.omg"])[0], 2),
        ],
    )


def stable_shared_slice_read_guard_cases():
    pos_src = rb"""
data Out { tag: u8; }

machine scan_punct(src: @[u8], idx: u64, out: @mutable Out) -> u8
requires idx < src.length terminates? {
    let b: u8 = src[idx];
    transition b {
        43 -> match idx + 1 < src.length && (src[idx + 1] == 37 || src[idx + 1] == 124 || src[idx + 1] == 33) {
            true -> suffix(src, idx, out),
            _ -> single(out)
        },
        _ -> 0
    }
    machine suffix(src: @[u8], idx: u64, out: @mutable Out) -> u8
    requires idx < src.length, idx + 1 < src.length terminates? {
        out.tag = src[idx + 1];
        42
    }
    machine single(out: @mutable Out) -> u8 terminates? {
        out.tag = 1;
        7
    }
}

machine main() -> u8 terminates? {
    mutable out: Out;
    let r: u8 = scan_punct("+%", 0, @mutable out);
    transition r == 42 && out.tag == 37 { true -> 42, _ -> 1 }
}
"""
    neg_mut_slice = rb"""
machine clear_buf(buf: @mutable [u8]) -> u8 requires buf.length >= 1 terminates? {
    buf[0] = 0;
    0
}

machine bad(buf: @mutable [u8]) -> u8 requires buf.length >= 1 terminates? {
    transition buf[0] > 0 {
        true -> {
            let _z: u8 = clear_buf(buf);
            buf[0] - 1
        },
        _ -> 0
    }
}

machine main() -> u8 terminates? {
    mutable b: [u8; 2] = [5, 6];
    bad(@mutable b[..])
}
"""
    neg_mut_index = rb"""
data Box { i: u64; }
machine bump(bx: @mutable Box) -> u8 terminates? { bx.i = 1; 0 }

machine bad(src: @[u8], bx: @mutable Box) -> u8 requires src.length >= 2 terminates? {
    transition bx.i < src.length && src[bx.i] > 0 {
        true -> {
            let _z: u8 = bump(bx);
            src[bx.i]
        },
        _ -> 0
    }
}

machine main() -> u8 terminates? {
    mutable bx: Box;
    bx.i = 0;
    bad("ab", @mutable bx)
}
"""
    return (
        [
            ("stable-shared-slice-read-guard",
             encode([("app", 0)], [], [(0, pos_src)], 0, b"main", paths=["main.omg"])[0], 42),
        ],
        [
            ("mutable-slice-read-guard-not-stable-refused",
             encode([("app", 0)], [], [(0, neg_mut_slice)], 0, b"main", paths=["main.omg"])[0], 2),
            ("mutable-index-slice-read-guard-not-stable-refused",
             encode([("app", 0)], [], [(0, neg_mut_index)], 0, b"main", paths=["main.omg"])[0], 2),
        ],
    )


def exact_u64_upper_bound_cases():
    pos_src = rb"""
data Pair64 [copy] {
    lo: u64;
    hi: u64;
}

machine u64_mul_wide(a: u64, b: u64) -> Pair64 terminates? {
    let a_lo: u64 = a & 4294967295u64;
    let a_hi: u64 = a >> 32;
    let b_lo: u64 = b & 4294967295u64;
    let b_hi: u64 = b >> 32;

    let p0: u64 = a_lo * b_lo;
    let p1: u64 = a_lo * b_hi;
    let p2: u64 = a_hi * b_lo;
    let p3: u64 = a_hi * b_hi;

    let mid1: u64 = (p0 >> 32) + (p1 & 4294967295u64);
    let mid2: u64 = mid1 + (p2 & 4294967295u64);

    let lo: u64 = (p0 & 4294967295u64) | ((mid2 & 4294967295u64) << 32);
    let hi: u64 = p3 + (p1 >> 32) + (p2 >> 32) + (mid2 >> 32);
    Pair64 { lo: lo, hi: hi }
}

machine guarded_prod_hi(a: u64, b: u64) -> u64 terminates? {
    transition a <= 4294967295u64 && b <= 4294967295u64 {
        true -> {
            let prod: u64 = a * b;
            (prod >> 32) + 1
        },
        _ -> 0
    }
}

machine main() -> u8 terminates? {
    let r1: Pair64 = u64_mul_wide(6, 7);
    let r2: Pair64 = u64_mul_wide(4294967296u64, 180388626432u64);
    let r3: Pair64 = u64_mul_wide(18446744073709551615u64, 18446744073709551615u64);
    let r4: u64 = guarded_prod_hi(4294967295u64, 4294967295u64);
    transition r1.lo == 42 && r1.hi == 0 && r2.lo == 0 && r2.hi == 42 &&
        r3.lo == 1 && r3.hi == 18446744073709551614u64 && r4 == 4294967295u64 {
        true -> 42,
        _ -> 1
    }
}
"""
    neg_plus_one = rb"""
machine bad_mul_wide(a: u64, b: u64) -> u64 terminates? {
    let a_lo: u64 = a & 4294967295u64;
    let a_hi: u64 = a >> 32;
    let b_lo: u64 = b & 4294967295u64;
    let b_hi: u64 = b >> 32;
    let p0: u64 = a_lo * b_lo;
    let p1: u64 = a_lo * b_hi;
    let p2: u64 = a_hi * b_lo;
    let p3: u64 = a_hi * b_hi;
    let mid1: u64 = (p0 >> 32) + (p1 & 4294967295u64);
    let mid2: u64 = mid1 + (p2 & 4294967295u64);
    p3 + (p1 >> 32) + (p2 >> 32) + (mid2 >> 32) + 1
}
machine main() -> u8 terminates? {
    let _r: u64 = bad_mul_wide(6, 7);
    42
}
"""
    neg_carry_three = rb"""
machine bad_carry(a: u64, b: u64) -> u64 terminates? {
    let a_lo: u64 = a & 4294967295u64;
    let a_hi: u64 = a >> 32;
    let b_lo: u64 = b & 4294967295u64;
    let b_hi: u64 = b >> 32;
    let p1: u64 = a_lo * b_hi;
    let p2: u64 = a_hi * b_lo;
    let p3: u64 = a_hi * b_hi;
    p3 + (p1 >> 32) + (p2 >> 32) + 3
}
machine main() -> u8 terminates? {
    let _r: u64 = bad_carry(6, 7);
    42
}
"""
    neg_mul_overflow = rb"""
machine bad_prod(a: u64, b: u64) -> u64 terminates? {
    transition a <= 4294967296u64 && b <= 4294967296u64 {
        true -> a * b,
        _ -> 0
    }
}
machine main() -> u8 terminates? {
    let _r: u64 = bad_prod(6, 7);
    42
}
"""
    neg_u32_sum = rb"""
machine bad_u32_sum(a: u32, b: u32) -> u32 terminates? {
    transition a <= 2147483648u32 && b <= 2147483648u32 {
        true -> a + b,
        _ -> 0
    }
}
machine main() -> u8 terminates? {
    let _r: u32 = bad_u32_sum(1, 2);
    42
}
"""
    return (
        [
            ("exact-u64-upper-mul-wide-and-sum",
             encode([("app", 0)], [], [(0, pos_src)], 0, b"main", paths=["main.omg"])[0], 42),
        ],
        [
            ("exact-u64-upper-mul-wide-plus-one-refused",
             encode([("app", 0)], [], [(0, neg_plus_one)], 0, b"main", paths=["main.omg"])[0], 2),
            ("exact-u64-upper-mul-wide-carry-three-refused",
             encode([("app", 0)], [], [(0, neg_carry_three)], 0, b"main", paths=["main.omg"])[0], 2),
            ("exact-u64-upper-mul-overflow-by-one-refused",
             encode([("app", 0)], [], [(0, neg_mul_overflow)], 0, b"main", paths=["main.omg"])[0], 2),
            ("exact-u64-upper-u32-sum-overflow-refused",
             encode([("app", 0)], [], [(0, neg_u32_sum)], 0, b"main", paths=["main.omg"])[0], 2),
        ],
    )


def unsigned_div_and_shift_interval_cases():
    pos_src = rb"""
data Words [copy] {
    limbs: [u64; 16];
}

machine set_bit(w: @mutable Words, bit: u64)
requires bit < 1024 terminates? {
    let idx: u64 = bit / 64;
    let sh: u64 = bit % 64;
    w.limbs[idx] = w.limbs[idx] | (1u64 << (sh as u8));
}

machine need_shl(ws: u64, bs: u64) -> u64
requires ws <= 16, bs < 64 terminates? {
    ws + bs
}

machine check_shl(bits: u64) -> u64
requires bits <= 1087 terminates? {
    let ws: u64 = bits / 64;
    let bs: u64 = bits % 64;
    need_shl(ws, bs)
}

machine top_nibble(v: u64) -> u8 terminates? {
    let tbl: [u8; 16] = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 42];
    let idx: u64 = v >> 60;
    tbl[idx]
}

machine main() -> u8 terminates? {
    mutable w: Words = Words { limbs: [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] };
    set_bit(@mutable w, 1023);
    let s: u64 = check_shl(1087);
    let n: u8 = top_nibble(18446744073709551615u64);
    transition w.limbs[15] == 9223372036854775808u64 && s == 79 && n == 42 {
        true -> 42,
        _ -> 1
    }
}
"""
    neg_div_oob = rb"""
data Words [copy] { limbs: [u64; 16]; }
machine bad_set(w: @mutable Words, bit: u64)
requires bit <= 1024 terminates? {
    let idx: u64 = bit / 64;
    w.limbs[idx] = 1;
}
machine main() -> u8 terminates? {
    mutable w: Words = Words { limbs: [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] };
    bad_set(@mutable w, 0);
    42
}
"""
    neg_div_scaled_oob = rb"""
machine need_16(ws: u64) -> u64 requires ws <= 16 terminates? { ws }
machine bad_shl(bits: u64) -> u64 requires bits <= 1088 terminates? {
    let ws: u64 = bits / 64;
    need_16(ws)
}
machine main() -> u8 terminates? {
    let _r: u64 = bad_shl(0);
    42
}
"""
    neg_shr_oob = rb"""
machine bad_nibble(v: u64) -> u8 terminates? {
    let tbl: [u8; 16] = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 42];
    let idx: u64 = v >> 59;
    tbl[idx]
}
machine main() -> u8 terminates? { bad_nibble(0) }
"""
    return (
        [
            ("unsigned-div-and-shift-interval-bounds",
             encode([("app", 0)], [], [(0, pos_src)], 0, b"main", paths=["main.omg"])[0], 42),
        ],
        [
            ("unsigned-div-interval-off-by-one-refused",
             encode([("app", 0)], [], [(0, neg_div_oob)], 0, b"main", paths=["main.omg"])[0], 2),
            ("unsigned-div-scaled-ceiling-off-by-one-refused",
             encode([("app", 0)], [], [(0, neg_div_scaled_oob)], 0, b"main", paths=["main.omg"])[0], 2),
            ("unsigned-shr-interval-off-by-one-refused",
             encode([("app", 0)], [], [(0, neg_shr_oob)], 0, b"main", paths=["main.omg"])[0], 2),
        ],
    )


def signed_negation_and_exit_contract_cases():
    pos_src = rb"""
machine abs_i64(v: i64) -> u64 terminates? {
    transition v < 0 {
        true -> abs_neg(v),
        _ -> v as u64
    }
}

machine abs_neg(v: i64) -> u64
requires v < 0 terminates? {
    match v == -9223372036854775808i64 {
        true -> 9223372036854775808u64,
        _ -> (0 - v) as u64
    }
}

machine floor_diff(nb0: u64, db0: u64, dec: bool) -> i64
ensures result >= -2048, result <= 2048 terminates? {
    let nb: i64 = (match nb0 <= 1024 { true -> nb0, _ -> 1024 }) as i64;
    let db: i64 = (match db0 <= 1024 { true -> db0, _ -> 1024 }) as i64;
    let est: i64 = nb - db;
    let _mag: u64 = match est < 0 {
        true -> (0 - est) as u64,
        _ -> est as u64
    };
    transition dec {
        true -> (est - 1),
        _ -> est
    }
}

machine use_range(x: i64) -> i64
requires x >= -2048, x <= 2048 terminates? {
    x + 2048
}

machine main() -> u8 terminates? {
    let a1: u64 = abs_i64(-42);
    let a2: u64 = abs_i64(-9223372036854775808i64);
    let e: i64 = floor_diff(20, 61, true);
    let u: i64 = use_range(e);
    transition a1 == 42 && a2 == 9223372036854775808u64 && e == -42 && u == 2006 {
        true -> 42,
        _ -> 1
    }
}
"""
    neg_no_min_guard = rb"""
machine bad_abs(v: i64) -> u64
requires v < 0 terminates? {
    (0 - v) as u64
}
machine main() -> u8 terminates? {
    let _r: u64 = bad_abs(-5);
    42
}
"""
    neg_exit_oob = rb"""
machine bad_diff(nb0: u64, db0: u64) -> i64
ensures result >= -1023 terminates? {
    let nb: i64 = (match nb0 <= 1024 { true -> nb0, _ -> 1024 }) as i64;
    let db: i64 = (match db0 <= 1024 { true -> db0, _ -> 1024 }) as i64;
    nb - db
}
machine main() -> u8 terminates? {
    let _r: i64 = bad_diff(0, 1);
    42
}
"""
    neg_caller_tight = rb"""
machine wide() -> i64
ensures result >= -2048, result <= 2048 terminates? {
    0
}
machine need_tight(x: i64) -> i64
requires x >= -2047 terminates? {
    x
}
machine main() -> u8 terminates? {
    let _r: i64 = need_tight(wide());
    42
}
"""
    neg_unbounded_rhs = rb"""
machine bad_sub(nb0: u64, db: i64) -> i64
ensures result >= -2048 terminates? {
    let nb: i64 = (match nb0 <= 1024 { true -> nb0, _ -> 1024 }) as i64;
    nb - db
}
machine main() -> u8 terminates? {
    let _r: i64 = bad_sub(0, 0);
    42
}
"""
    return (
        [
            ("signed-negation-sub-split-and-exit-contracts",
             encode([("app", 0)], [], [(0, pos_src)], 0, b"main", paths=["main.omg"])[0], 42),
        ],
        [
            ("signed-negation-without-i64-min-guard-refused",
             encode([("app", 0)], [], [(0, neg_no_min_guard)], 0, b"main", paths=["main.omg"])[0], 2),
            ("signed-exit-contract-body-out-of-range-refused",
             encode([("app", 0)], [], [(0, neg_exit_oob)], 0, b"main", paths=["main.omg"])[0], 2),
            ("signed-exit-contract-caller-too-tight-refused",
             encode([("app", 0)], [], [(0, neg_caller_tight)], 0, b"main", paths=["main.omg"])[0], 2),
            ("signed-sub-split-unbounded-rhs-refused",
             encode([("app", 0)], [], [(0, neg_unbounded_rhs)], 0, b"main", paths=["main.omg"])[0], 2),
        ],
    )


def shifted_mask_and_bounds_cases():
    pos_src = rb"""
machine qnan_bits(exp_bits: u64, frac_bits: u64) -> u64
requires exp_bits >= 2, exp_bits <= 11, frac_bits >= 1, frac_bits <= 52, exp_bits + frac_bits <= 63 terminates? {
    (((1u64 << (exp_bits as u8)) - 1) << (frac_bits as u8)) | (1u64 << ((frac_bits - 1) as u8))
}

machine main() -> u8 terminates? {
    let q64: u64 = qnan_bits(11, 52);
    let q32: u64 = qnan_bits(8, 23);
    transition q64 == 9221120237041090560u64 && q32 == 2143289344u64 {
        true -> 42,
        _ -> 1
    }
}
"""
    neg_zero_base = rb"""
machine bad_zero(s: u64) -> u64
requires s <= 11 terminates? {
    (0u64 << (s as u8)) - 1
}
machine main() -> u8 terminates? {
    let _r: u64 = bad_zero(3);
    42
}
"""
    neg_unbounded_base = rb"""
machine bad_base(x: u64, s: u64) -> u64
requires x <= 15, s <= 4 terminates? {
    (x << (s as u8)) - 1
}
machine main() -> u8 terminates? {
    let _r: u64 = bad_base(1, 2);
    42
}
"""
    neg_shift_overflow = rb"""
machine bad_qnan(exp_bits: u64, frac_bits: u64) -> u64
requires exp_bits >= 2, exp_bits <= 12, frac_bits >= 1, frac_bits <= 53 terminates? {
    ((1u64 << (exp_bits as u8)) - 1) << (frac_bits as u8)
}
machine main() -> u8 terminates? {
    let _r: u64 = bad_qnan(8, 23);
    42
}
"""
    return (
        [
            ("shifted-mask-lower-and-tight-width",
             encode([("app", 0)], [], [(0, pos_src)], 0, b"main", paths=["main.omg"])[0], 42),
        ],
        [
            ("shifted-mask-zero-base-sub-underflow-refused",
             encode([("app", 0)], [], [(0, neg_zero_base)], 0, b"main", paths=["main.omg"])[0], 2),
            ("shifted-mask-unbounded-base-sub-underflow-refused",
             encode([("app", 0)], [], [(0, neg_unbounded_base)], 0, b"main", paths=["main.omg"])[0], 2),
            ("shifted-mask-chained-shift-overflow-refused",
             encode([("app", 0)], [], [(0, neg_shift_overflow)], 0, b"main", paths=["main.omg"])[0], 2),
        ],
    )


def signed_composed_shift_sub_cases():
    pos_src = rb"""
machine ieee_shift(frac_bits: u64, bias_u: u64, exp: i64, subnormal: bool) -> i64
requires frac_bits >= 1, frac_bits <= 52, exp >= -2048, exp <= 2048 terminates? {
    let bias: i64 = (match bias_u <= 1023 { true -> bias_u, _ -> 1023 }) as i64;
    let min_exp: i64 = 1 - bias;
    let prec: i64 = (frac_bits + 1) as i64;
    match subnormal {
        true -> (frac_bits as i64) - min_exp,
        _ -> prec - 1 - exp
    }
}

machine main() -> u8 terminates? {
    let s1: i64 = ieee_shift(52, 1023, -1050, true);
    let s2: i64 = ieee_shift(52, 1023, 10, false);
    transition s1 == 1074 && s2 == 42 {
        true -> 42,
        _ -> 1
    }
}
"""
    neg_unbounded_bias = rb"""
machine bad_shift(frac_bits: u64, bias: i64) -> i64
requires frac_bits >= 1, frac_bits <= 52 terminates? {
    let min_exp: i64 = 1 - bias;
    (frac_bits as i64) - min_exp
}
machine main() -> u8 terminates? {
    let _r: i64 = bad_shift(52, 1023);
    42
}
"""
    return (
        [
            ("signed-composed-shift-subtraction",
             encode([("app", 0)], [], [(0, pos_src)], 0, b"main", paths=["main.omg"])[0], 42),
        ],
        [
            ("signed-composed-shift-unbounded-bias-refused",
             encode([("app", 0)], [], [(0, neg_unbounded_bias)], 0, b"main", paths=["main.omg"])[0], 2),
        ],
    )


def signed_i64_multiply_cases():
    pos_src = rb"""
machine acc_exp(eval: i64, d: i64) -> i64
requires d >= 0, d < 10 terminates? {
    match eval >= 0 && eval < 100000 {
        true -> eval * 10 + d,
        _ -> 100000
    }
}

machine need_le_7(x: i64) -> i64
requires x <= 7 terminates? { x }

machine need_ge_neg7(x: i64) -> i64
requires x >= -7 terminates? { x }

machine check_scaled(a: i64, b: i64) -> i64
requires a >= -2, a <= 2, b >= -2, b <= 2 terminates? {
    let p1: i64 = need_le_7(a * 3);
    let p2: i64 = need_ge_neg7(b * 3);
    let p3: i64 = need_le_7(b * (-3));
    let p4: i64 = need_ge_neg7(a * (-3));
    let u0: i64 = a * 0;
    let u1: i64 = a * 1;
    let un: i64 = b * (-1);
    transition p1 == 6 && p2 == -6 && p3 == 6 && p4 == -6 {
        true -> u0 + u1 + un,
        _ -> 0
    }
}

machine neg_guarded(v: i64) -> i64 terminates? {
    transition v != -9223372036854775808i64 {
        true -> v * (-1),
        _ -> 0
    }
}

machine main() -> u8 terminates? {
    let e: i64 = acc_exp(4, 2);
    let s: i64 = check_scaled(2, -2);
    let n: i64 = neg_guarded(-12);
    transition e == 42 && s == 4 && n == 12 {
        true -> 42,
        _ -> 1
    }
}
"""
    neg_unbounded = rb"""
machine bad_mul(a: i64, b: i64) -> i64 terminates? { a * b }
machine main() -> u8 terminates? {
    let _r: i64 = bad_mul(6, 7);
    42
}
"""
    neg_neg_one_unguarded = rb"""
machine bad_neg(v: i64) -> i64 terminates? { v * (-1) }
machine main() -> u8 terminates? {
    let _r: i64 = bad_neg(7);
    42
}
"""
    neg_pos_ceil_off_by_one = rb"""
machine need_le_8(x: i64) -> i64
requires x <= 8 terminates? { x }
machine bad_ceil(a: i64) -> i64
requires a >= 0, a <= 3 terminates? { need_le_8(a * 3) }
machine main() -> u8 terminates? {
    let _r: i64 = bad_ceil(2);
    42
}
"""
    neg_floor_off_by_one = rb"""
machine need_ge_neg8(x: i64) -> i64
requires x >= -8 terminates? { x }
machine bad_floor(a: i64) -> i64
requires a >= -3, a <= 0 terminates? { need_ge_neg8(a * 3) }
machine main() -> u8 terminates? {
    let _r: i64 = bad_floor(-2);
    42
}
"""
    neg_factor_off_by_one = rb"""
machine need_le_8(x: i64) -> i64
requires x <= 8 terminates? { x }
machine bad_neg_factor(a: i64) -> i64
requires a >= -3, a <= 0 terminates? { need_le_8(a * (-3)) }
machine main() -> u8 terminates? {
    let _r: i64 = bad_neg_factor(-2);
    42
}
"""
    return (
        [
            ("signed-i64-multiply-and-scaled-ranges",
             encode([("app", 0)], [], [(0, pos_src)], 0, b"main", paths=["main.omg"])[0], 42),
        ],
        [
            ("signed-mul-unbounded-refused",
             encode([("app", 0)], [], [(0, neg_unbounded)], 0, b"main", paths=["main.omg"])[0], 2),
            ("signed-mul-neg-one-unguarded-refused",
             encode([("app", 0)], [], [(0, neg_neg_one_unguarded)], 0, b"main", paths=["main.omg"])[0], 2),
            ("signed-mul-pos-ceil-off-by-one-refused",
             encode([("app", 0)], [], [(0, neg_pos_ceil_off_by_one)], 0, b"main", paths=["main.omg"])[0], 2),
            ("signed-mul-neg-floor-off-by-one-refused",
             encode([("app", 0)], [], [(0, neg_floor_off_by_one)], 0, b"main", paths=["main.omg"])[0], 2),
            ("signed-mul-neg-factor-off-by-one-refused",
             encode([("app", 0)], [], [(0, neg_factor_off_by_one)], 0, b"main", paths=["main.omg"])[0], 2),
        ],
    )


def nested_block_match_and_suffixed_pattern_cases():
    pos_src = rb"""
machine nested_else_chain(a: bool, b: bool, x: u64, y: u64) -> u64
requires x <= 100, y <= 100 terminates? {
    match a {
        true -> 1u64,
        _ -> match b {
            true -> 2u64,
            _ -> {
                let s: u64 = x + y;
                match s <= 200u64 {
                    true -> s,
                    _ -> 0u64
                }
            }
        }
    }
}

machine nested_true_chain(a: bool, b: bool, x: u64) -> u64
requires x <= 100 terminates? {
    match a {
        true -> match b {
            true -> {
                let t: u64 = x + 3u64;
                t
            },
            _ -> 1u64
        },
        _ -> 0u64
    }
}

machine copy_into(src: @[u8], i: u64, out: @mutable [u8], pos: u64) -> u64
requires i <= src.length, pos <= out.length terminates? {
    transition i < src.length {
        true ->
            match pos < out.length {
                true -> {
                    out[pos] = src[i];
                    copy_into(src, i + 1, out, pos + 1)
                },
                _ -> pos
            },
        _ -> pos
    }
}

machine trans_plain_match_plus(flag: bool, inner: bool) -> u64 terminates? {
    transition flag {
        true -> match inner {
            true -> 10u64,
            _ -> 20u64
        } + 1u64,
        _ -> 0u64
    }
}

machine match_u8_suffix(b: u8) -> u64 terminates? {
    match b {
        92u8 -> 2u64,
        34u8 -> 3u64,
        _ -> 0u64
    }
}

machine main() -> u8 terminates? {
    let a: u64 = nested_else_chain(false, false, 10, 5);
    let b: u64 = nested_true_chain(true, true, 7);
    mutable buf: [u8; 8];
    let c: u64 = copy_into("abcd", 0, @mutable buf[..], 0);
    let d: u64 = trans_plain_match_plus(true, true);
    let e: u64 = match_u8_suffix(92u8);
    transition a == 15 && b == 10 && c == 4 && buf[0] == 97u8 && d == 11 && e == 2 {
        true -> 42,
        _ -> 1
    }
}
"""
    neg_mutable_idx_clobbered = rb"""
machine bad_write(out: @mutable [u8]) -> u64 terminates? {
    mutable pos: u64 = 0;
    match pos < out.length {
        true -> {
            pos = 1;
            out[pos] = 1u8;
            pos
        },
        _ -> 0
    }
}
machine main() -> u8 terminates? {
    mutable buf: [u8; 1];
    let _r: u64 = bad_write(@mutable buf[..]);
    42
}
"""
    neg_suffix_mismatch = rb"""
machine bad_pat(b: u8) -> u64 terminates? {
    match b {
        92u64 -> 1u64,
        _ -> 0u64
    }
}
machine main() -> u8 terminates? {
    let _r: u64 = bad_pat(92u8);
    42
}
"""
    neg_out_of_order_guard = rb"""
machine bad_copy(src: @[u8], i: u64, out: @mutable [u8], pos: u64) -> u64
requires i <= src.length, pos <= out.length terminates? {
    transition i < src.length {
        true ->
            match pos <= out.length {
                true -> {
                    out[pos] = src[i];
                    pos
                },
                _ -> pos
            },
        _ -> pos
    }
}
machine main() -> u8 terminates? {
    mutable buf: [u8; 4];
    let _r: u64 = bad_copy("a", 0, @mutable buf[..], 0);
    42
}
"""
    return (
        [
            ("nested-block-match-transition-arm-and-suffixed-patterns",
             encode([("app", 0)], [], [(0, pos_src)], 0, b"main", paths=["main.omg"])[0], 42),
        ],
        [
            ("match-arm-mutable-slice-index-clobbered-refused",
             encode([("app", 0)], [], [(0, neg_mutable_idx_clobbered)], 0, b"main", paths=["main.omg"])[0], 2),
            ("match-suffixed-integer-pattern-mismatch-refused",
             encode([("app", 0)], [], [(0, neg_suffix_mismatch)], 0, b"main", paths=["main.omg"])[0], 1),
            ("match-arm-inclusive-slice-index-refused",
             encode([("app", 0)], [], [(0, neg_out_of_order_guard)], 0, b"main", paths=["main.omg"])[0], 2),
        ],
    )


def modulo_order_and_field_bounds_cases():
    pos_src = rb"""
data Span [copy] {
    start: u64;
    end: u64;
}

machine pad_to_align(header: u64, align: u64) -> u64
    requires align > 0
{
    let rem: u64 = header % align;
    match rem == 0 {
        true -> 0u64,
        _ -> align - rem
    }
}

machine bounded_lookup(base: u16, limit: u16, code: u64) -> u64
    requires code >= 1
{
    let cnt: u64 = limit as u64;
    match code <= cnt {
        true -> (base as u64) + (code - 1),
        _ -> 0u64
    }
}

machine span_first(src: @[u8], span: Span) -> u8
    terminates?
{
    match span.start <= span.end && span.end <= src.length {
        true -> read_span(src, span.start, span.end),
        _ -> 0u8
    }

    machine read_span(s: @[u8], i: u64, end: u64) -> u8
        requires i <= end && end <= s.length
    {
        match i < end {
            true -> s[i],
            _ -> 0u8
        }
    }
}

machine clamped_len(src: @[u8], off: u64) -> u64
    terminates?
{
    let lim: u64 = match off <= src.length {
        true -> off,
        _ -> src.length
    };
    accept_limit(src, lim)

    machine accept_limit(s: @[u8], n: u64) -> u64
        requires n <= s.length
    {
        n
    }
}

machine main() -> u8 terminates? {
    let p: u64 = pad_to_align(18u64, 8u64);
    let idx: u64 = bounded_lookup(10u16, 20u16, 5u64);
    mutable buf: [u8; 4];
    buf[0] = 65u8; buf[1] = 66u8; buf[2] = 67u8; buf[3] = 68u8;
    let sp: Span = Span { start: 1, end: 3 };
    let ch: u8 = span_first(@buf[0..4], sp);
    let c1: u64 = clamped_len(@buf[0..4], 10u64);
    let c2: u64 = clamped_len(@buf[0..4], 2u64);
    match p == 6u64 && idx == 14u64 && ch == 66u8 && c1 == 4u64 && c2 == 2u64 {
        true -> 42,
        _ -> 1
    }
}
"""
    neg_mut_mod = rb"""
machine bad(h: u64) -> u64 {
    mutable d: u64 = 8u64;
    let r: u64 = h % d;
    d = 2u64;
    d - r
}
machine main() -> u8 { let _: u64 = bad(7u64); 0 }
"""
    neg_mut_upper = rb"""
machine bad(code: u64) -> u64 {
    mutable m: u64 = 10u64;
    match code <= m {
        true -> code + 1,
        _ -> 0u64
    }
}
machine main() -> u8 { let _: u64 = bad(5u64); 0 }
"""
    neg_mut_field = rb"""
data Span [copy] {
    start: u64;
    end: u64;
}
machine bad(src: @[u8]) -> u8 {
    mutable sp: Span = Span { start: 0, end: 1 };
    match sp.end < src.length {
        true -> {
            sp.end = 999;
            src[sp.end]
        },
        _ -> 0u8
    }
}
machine main() -> u8 {
    mutable buf: [u8; 2];
    buf[0] = 1u8; buf[1] = 2u8;
    bad(@buf[0..2])
}
"""
    neg_bad_clamp = rb"""
machine bad(src: @[u8], off: u64) -> u64
    terminates?
{
    let lim: u64 = match off <= src.length {
        true -> off,
        _ -> off
    };
    accept_limit(src, lim)

    machine accept_limit(s: @[u8], n: u64) -> u64
        requires n <= s.length
    {
        n
    }
}
machine main() -> u8 terminates? {
    mutable buf: [u8; 2];
    let _: u64 = bad(@buf[0..2], 5u64);
    0
}
"""
    return (
        [
            ("modulo-order-and-field-bounds",
             encode([("app", 0)], [], [(0, pos_src)], 0, b"main", paths=["main.omg"])[0], 42),
        ],
        [
            ("modulo-mutable-divisor-refused",
             encode([("app", 0)], [], [(0, neg_mut_mod)], 0, b"main", paths=["main.omg"])[0], 2),
            ("compare-word-upper-mutable-rhs-refused",
             encode([("app", 0)], [], [(0, neg_mut_upper)], 0, b"main", paths=["main.omg"])[0], 2),
            ("same-unsigned-atom-mutable-field-refused",
             encode([("app", 0)], [], [(0, neg_mut_field)], 0, b"main", paths=["main.omg"])[0], 2),
            ("match-slice-clamp-unbounded-else-refused",
             encode([("app", 0)], [], [(0, neg_bad_clamp)], 0, b"main", paths=["main.omg"])[0], 2),
        ],
    )


def statement_arm_impure_conjunct_and_entry_u64_cases():
    pos_src = rb"""
machine is_ok(b: u8) -> bool {
    (b & 192u8) == 128u8
}

machine check_pair(bytes: @[u8], p1: u64, end: u64, b1: u8) -> bool
    requires p1 < end && end <= bytes.length
    terminates?
{
    let p2: u64 = p1 + 1;
    let b1_ok: bool = is_ok(b1);
    match b1_ok && p2 < end {
        true ->
            match is_ok(bytes[p2]) {
                true -> true,
                _ -> false
            },
        _ -> false
    }
}

machine accept_cap(n: u64) -> u64
    requires n <= 100
{
    n
}

machine sum_in_cap(start: u64, len: u64) -> u64 {
    match start <= 100 && len <= 100 - start {
        true -> accept_cap(start + len),
        _ -> 0
    }
}

machine count_step(limit: u64, i: u64, nl: u64, flag: bool) -> u64
    requires i <= limit && nl <= i
{
    transition i < limit {
        true ->
            match flag {
                true -> nl + 1,
                _ -> nl
            },
        _ -> nl
    }
}

machine main() -> u8 terminates? {
    mutable buf: [u8; 3];
    buf[0] = 128u8; buf[1] = 128u8; buf[2] = 128u8;
    let ok: bool = check_pair(@buf[0..3], 0, 3, 128u8);
    let s: u64 = sum_in_cap(30, 12);
    let c: u64 = count_step(10, 4, 2, true);
    match ok && s == 42 && c == 3 {
        true -> 42,
        _ -> 1
    }
}
"""
    neg_mut_leaf = rb"""
machine is_ok(b: u8) -> bool { (b & 192u8) == 128u8 }
machine bad(bytes: @[u8], end: u64) -> u8
    requires end <= bytes.length
{
    mutable idx: u64 = 0;
    match is_ok(128u8) && idx < end {
        true -> {
            idx = 999;
            bytes[idx]
        },
        _ -> 0u8
    }
}
machine main() -> u8 {
    mutable buf: [u8; 2];
    bad(@buf[0..2], 2)
}
"""
    neg_sum_cap = rb"""
machine accept_cap(n: u64) -> u64
    requires n <= 100
{
    n
}
machine bad(start: u64, len: u64) -> u64 {
    match start <= 101 && len <= 101 - start {
        true -> accept_cap(start + len),
        _ -> 0
    }
}
machine main() -> u8 { let _: u64 = bad(50, 50); 0 }
"""
    neg_unrelated_u64 = rb"""
machine bad(limit: u64, i: u64, other: u64) -> u64
    requires i <= limit
{
    transition i < limit {
        true -> other + 1,
        _ -> other
    }
}
machine main() -> u8 { let _: u64 = bad(10, 4, 2); 0 }
"""
    return (
        [
            ("statement-arm-impure-conjunct-and-entry-u64",
             encode([("app", 0)], [], [(0, pos_src)], 0, b"main", paths=["main.omg"])[0], 42),
        ],
        [
            ("statement-arm-mutable-leaf-clobbered-refused",
             encode([("app", 0)], [], [(0, neg_mut_leaf)], 0, b"main", paths=["main.omg"])[0], 2),
            ("sum-ceiling-off-by-one-refused",
             encode([("app", 0)], [], [(0, neg_sum_cap)], 0, b"main", paths=["main.omg"])[0], 2),
            ("entry-u64-successor-unrelated-param-refused",
             encode([("app", 0)], [], [(0, neg_unrelated_u64)], 0, b"main", paths=["main.omg"])[0], 2),
        ],
    )


def ordinary_call_stable_conjunct_and_mut_slice_len_cases():
    pos_src = rb"""
machine is_cont(b: u8) -> bool { (b & 192u8) == 128u8 }

machine check_third(bytes: @[u8], p2: u64, end: u64) -> bool
    requires p2 < end && end <= bytes.length
{
    is_cont(bytes[p2])
}

machine check_second(bytes: @[u8], p1: u64, end: u64, b0: u8, b1: u8) -> bool
    requires p1 < end && end <= bytes.length
{
    let p2: u64 = p1 + 1;
    let b1_ok: bool = match b0 == 240u8 {
        true -> b1 >= 144u8 && b1 <= 191u8,
        _ -> is_cont(b1)
    };
    match b1_ok && p2 < end {
        true -> check_third(bytes, p2, end),
        _ -> false
    }
}

machine write_rest(out: @mutable [u8], pos: u64) -> u64
    requires pos <= out.length
{
    match pos < out.length {
        true -> {
            out[pos] = 66u8;
            pos + 1
        },
        _ -> pos
    }
}

machine start_write(out: @mutable [u8]) -> u64
    requires out.length >= 2
{
    out[0] = 65u8;
    write_rest(out, 1)
}

machine main() -> u8 {
    mutable u: [u8; 3];
    u[0] = 240u8; u[1] = 150u8; u[2] = 128u8;
    let ok: bool = check_second(@u[0..3], 1, 3, 240u8, 150u8);
    mutable out: [u8; 4];
    let n: u64 = start_write(@mutable out[0..4]);
    match ok && n == 2 && out[0] == 65u8 && out[1] == 66u8 {
        true -> 42,
        _ -> 1
    }
}
"""
    neg_mut_conj = rb"""
machine is_cont(b: u8) -> bool { (b & 192u8) == 128u8 }
machine need_lt(bytes: @[u8], idx: u64, end: u64) -> bool
    requires idx < end && end <= bytes.length
{
    is_cont(bytes[idx])
}
machine bad(bytes: @[u8], end: u64, b1: u8) -> bool
    requires end <= bytes.length
{
    mutable idx: u64 = 0;
    let ok: bool = is_cont(b1);
    match ok && idx < end {
        true -> {
            idx = end;
            need_lt(bytes, idx, end)
        },
        _ -> false
    }
}
machine main() -> u8 {
    mutable u: [u8; 2];
    let _: bool = bad(@u[0..2], 2, 128u8);
    0
}
"""
    neg_mut_slice_oob = rb"""
machine write_rest(out: @mutable [u8], pos: u64) -> u64
    requires pos <= out.length
{
    pos
}
machine bad(out: @mutable [u8]) -> u64
    requires out.length >= 1
{
    out[0] = 65u8;
    write_rest(out, 2)
}
machine main() -> u8 {
    mutable out: [u8; 2];
    let _: u64 = bad(@mutable out[0..2]);
    0
}
"""
    return (
        [
            ("ordinary-call-stable-conjunct-and-mut-slice-len",
             encode([("app", 0)], [], [(0, pos_src)], 0, b"main", paths=["main.omg"])[0], 42),
        ],
        [
            ("ordinary-call-mutable-conjunct-refused",
             encode([("app", 0)], [], [(0, neg_mut_conj)], 0, b"main", paths=["main.omg"])[0], 2),
            ("mut-slice-length-exceeded-after-write-refused",
             encode([("app", 0)], [], [(0, neg_mut_slice_oob)], 0, b"main", paths=["main.omg"])[0], 2),
        ],
    )


def literal_pair_wrapping_u32_and_stable_slice_term_cases():
    policy_core = b"public domain<T> T::Wrapping; public domain<T> T::Trapping;\n"

    def wrap_pkg(src):
        units = [(0, src), (1, policy_core)]
        paths = ["main.omg", "numeric/numeric_policy.omg"]
        return encode([("app", 0), ("omega", 1)], [], units, 0, b"main", paths=paths)[0]

    pos_src = rb"""
use {omega}/language/core/numeric/numeric_policy.omg;

data Flag { busy: u64; }

machine use_pair(step_t: u64) -> u64
    requires step_t == 58 || step_t == 65
{
    let a: u64 = forward_pair(step_t);
    match step_t <= 65 && step_t >= 58 {
        true -> a,
        _ -> 0
    }
}

machine forward_pair(x: u64) -> u64
    requires x == 58 || x == 65
{
    x - 58
}

machine wadd32(a: u32, b: u32) -> u32 {
    let aw: u32 in |numeric_policy|::Wrapping = a as + |numeric_policy|::Wrapping;
    let bw: u32 in |numeric_policy|::Wrapping = b as + |numeric_policy|::Wrapping;
    let r: u32 in |numeric_policy|::Wrapping = aw + bw;
    r as - |numeric_policy|::Wrapping
}

machine wsub32(a: u32, b: u32) -> u32 {
    let aw: u32 in |numeric_policy|::Wrapping = a as + |numeric_policy|::Wrapping;
    let bw: u32 in |numeric_policy|::Wrapping = b as + |numeric_policy|::Wrapping;
    let r: u32 in |numeric_policy|::Wrapping = aw - bw;
    r as - |numeric_policy|::Wrapping
}

machine wmul32(a: u32, b: u32) -> u32 {
    let aw: u32 in |numeric_policy|::Wrapping = a as + |numeric_policy|::Wrapping;
    let bw: u32 in |numeric_policy|::Wrapping = b as + |numeric_policy|::Wrapping;
    let r: u32 in |numeric_policy|::Wrapping = aw * bw;
    r as - |numeric_policy|::Wrapping
}

machine wshl32(a: u32, s: u8) -> u32 {
    let aw: u32 in |numeric_policy|::Wrapping = a as + |numeric_policy|::Wrapping;
    let r: u32 in |numeric_policy|::Wrapping = aw << s;
    r as - |numeric_policy|::Wrapping
}

machine cast_wide_i32(raw: u32) -> i32 {
    match raw < 2147483648u32 {
        true -> raw as i32,
        _ -> 0i32
    }
}

machine cast_wide_i64(raw: u64) -> i64 {
    match raw < 9223372036854775808u64 {
        true -> raw as i64,
        _ -> 0i64
    }
}

machine bump_val(x: u32) -> u32 { wadd32(x, 1u32) }

machine run_sibling(acc: u32, t: u64) -> u32
    requires t <= 4
    terminates?
{
    transition t < 4 {
        true -> run_sibling(bump_val(acc), t + 1),
        _ -> acc
    }
}

machine consume_chunk(f: @mutable Flag, block: @[u8], base: u64)
    requires base <= block.length && 64 <= block.length - base
{
    f.busy = block[base] as u64;
}

machine finish_chunk(block: @[u8], pos: u64) -> u64
    requires pos <= block.length
{
    pos
}

machine feed_chunk(f: @mutable Flag, data: @[u8], pos: u64) -> u64
    requires pos < data.length
{
    match f.busy == 0 && 64 <= data.length - pos {
        true -> {
            consume_chunk(f, data, pos);
            finish_chunk(data, pos + 64)
        },
        _ -> pos
    }
}

machine main() -> u8 terminates? {
    let p_sel: u64 = match true { true -> 58, _ -> 65 };
    let p1: u64 = use_pair(p_sel);
    let p2: u64 = use_pair(65);
    let wa: u32 = wadd32(4294967295u32, 2u32);
    let ws: u32 = wsub32(1u32, 3u32);
    let wm: u32 = wmul32(4294967295u32, 4294967295u32);
    let wl: u32 = wshl32(1u32, 33u8);
    let ci32: i32 = cast_wide_i32(2147483647u32);
    let ci64: i64 = cast_wide_i64(9223372036854775807u64);
    let sib: u32 = run_sibling(10u32, 0);
    mutable fl: Flag;
    mutable buf: [u8; 64];
    buf[0] = 7u8;
    let next_pos: u64 = feed_chunk(@mutable fl, @buf[..], 0);
    match p1 == 0 && p2 == 7 &&
        wa == 1u32 && ws == 4294967294u32 && wm == 1u32 && wl == 2u32 &&
        ci32 == 2147483647i32 && ci64 == 9223372036854775807i64 &&
        sib == 14u32 && fl.busy == 7 && next_pos == 64 {
        true -> 42u8,
        _ -> 1u8
    }
}
"""

    neg_pair_middle = rb"""
machine need_pair(step_t: u64) -> u64
    requires step_t == 58 || step_t == 65
{ step_t }
machine main() -> u8 {
    let _: u64 = need_pair(60);
    0
}
"""

    neg_pair_too_tight = rb"""
machine need_le64(x: u64) -> u64 requires x <= 64 { x }
machine bad(step_t: u64) -> u64
    requires step_t == 58 || step_t == 65
{ need_le64(step_t) }
machine main() -> u8 {
    let _: u64 = bad(58);
    0
}
"""

    neg_wide_i32_le = rb"""
machine bad(raw: u32) -> i32 {
    match raw <= 2147483648u32 {
        true -> raw as i32,
        _ -> 0i32
    }
}
machine main() -> u8 { let _: i32 = bad(0u32); 0 }
"""

    neg_wrap32_implicit_drop = rb"""
use {omega}/language/core/numeric/numeric_policy.omg;
machine bad(a: u32) -> u32 {
    let aw: u32 in |numeric_policy|::Wrapping = a as + |numeric_policy|::Wrapping;
    aw + 1u32
}
machine main() -> u8 { let _: u32 = bad(1u32); 0 }
"""

    neg_mut_sibling_arg = rb"""
machine bump_m(m: @mutable u64) -> u32 { m = 10; 0u32 }
machine need_le2(tag: u32, t: u64) -> u64 requires t <= 2 { t }
machine bad() -> u64 {
    mutable m: u64 = 0;
    match m < 2 {
        true -> need_le2(bump_m(@mutable m), m + 1),
        _ -> 0
    }
}
machine main() -> u8 { let _: u64 = bad(); 0 }
"""

    neg_slice_short_63 = rb"""
data Flag { busy: u64; }
machine consume_chunk(f: @mutable Flag, block: @[u8], base: u64)
    requires base <= block.length && 64 <= block.length - base
{ f.busy = 1; }
machine bad(f: @mutable Flag, data: @[u8], pos: u64) requires pos < data.length {
    match 63 <= data.length - pos {
        true -> { consume_chunk(f, data, pos); },
        _ -> {}
    };
}
machine main() -> u8 { mutable f: Flag; mutable b: [u8; 64]; bad(@mutable f, @b[..], 0); 0 }
"""

    return (
        [
            ("literal-pair-wrapping-u32-and-stable-slice-term", wrap_pkg(pos_src), 42),
        ],
        [
            ("literal-pair-middle-value-refused",
             encode([("app", 0)], [], [(0, neg_pair_middle)], 0, b"main", paths=["main.omg"])[0], 2),
            ("literal-pair-tighter-bound-refused",
             encode([("app", 0)], [], [(0, neg_pair_too_tight)], 0, b"main", paths=["main.omg"])[0], 2),
            ("wide-i32-inclusive-bound-refused",
             encode([("app", 0)], [], [(0, neg_wide_i32_le)], 0, b"main", paths=["main.omg"])[0], 2),
            ("wrapping-u32-implicit-drop-refused", wrap_pkg(neg_wrap32_implicit_drop), 1),
            ("mutable-bound-arg-with-sibling-call-refused",
             encode([("app", 0)], [], [(0, neg_mut_sibling_arg)], 0, b"main", paths=["main.omg"])[0], 2),
            ("statement-arm-slice-term-short-63-refused",
             encode([("app", 0)], [], [(0, neg_slice_short_63)], 0, b"main", paths=["main.omg"])[0], 2),
        ],
    )


def block_armed_integer_match_and_mut_slice_chain_cases():
    pos_src = rb"""
data Counter [copy] { calls: u64; }

machine next_tag(c: @mutable Counter, v: u8) -> u8 {
    match c.calls < 100 {
        true -> { c.calls = c.calls + 1; },
        _ -> {}
    };
    v
}

machine classify_block_first(c: @mutable Counter, v: u8) -> u64 {
    match next_tag(c, v) {
        2u8 -> {
            let bonus: u64 = 10;
            bonus + 2
        },
        1u8 -> 20,
        _ -> match v == 0u8 {
            true -> 30,
            _ -> 40
        }
    }
}

machine classify_plain_then_block(x: u64) -> u64 {
    match x {
        0u64 -> 1,
        2u64 -> {
            let exact: u64 = x - 2;
            exact + 5
        },
        _ -> {
            let base: u64 = 7;
            base + 2
        }
    }
}

machine classify_let_joined_int(x: u64) -> u64 {
    let out: u64 = match x {
        0u64 -> 1,
        2u64 -> {
            x - 2 + 5
        },
        _ -> {
            9
        }
    };
    out
}

machine classify_guarded_blocks(a: u64, b: u64) -> u64 {
    match {
        a < 10 -> {
            let r: u64 = 10 - a;
            r
        },
        b < 20 -> {
            let r: u64 = 20 - b;
            r
        },
        _ -> {
            let r: u64 = 3;
            r
        }
    }
}

machine fill_mut_slice(buf: @mutable [u8], n: u64)
    requires n <= buf.length
    terminates?
{
    step(buf, 0, n)

    machine step(buf: @mutable [u8], i: u64, n: u64)
        requires i <= n && n <= buf.length
        terminates?
    {
        transition i < n {
            true -> {
                buf[i] = 7u8;
                step(buf, i + 1, n)
            },
            _ -> {}
        }
    }
}

machine main() -> u8 terminates? {
    mutable c: Counter = Counter { calls: 0 };
    let r2: u64 = classify_block_first(@mutable c, 2u8);
    let r1: u64 = classify_block_first(@mutable c, 1u8);
    let r0: u64 = classify_block_first(@mutable c, 0u8);
    let r9: u64 = classify_block_first(@mutable c, 9u8);
    let single_eval: bool = c.calls == 4 && r2 == 12 && r1 == 20 && r0 == 30 && r9 == 40;

    let p0: u64 = classify_plain_then_block(0);
    let p2: u64 = classify_plain_then_block(2);
    let p5: u64 = classify_plain_then_block(5);
    let j0: u64 = classify_let_joined_int(0);
    let j2: u64 = classify_let_joined_int(2);
    let j5: u64 = classify_let_joined_int(5);
    let plain_then_block_ok: bool = p0 == 1 && p2 == 5 && p5 == 9 && j0 == 1 && j2 == 5 && j5 == 9;

    let g1: u64 = classify_guarded_blocks(4, 100);
    let g2: u64 = classify_guarded_blocks(50, 15);
    let g3: u64 = classify_guarded_blocks(50, 50);
    let guarded_ok: bool = g1 == 6 && g2 == 5 && g3 == 3;

    mutable buf: [u8; 4] = [0u8, 0u8, 0u8, 0u8];
    fill_mut_slice(@mutable buf[..], 4);
    let slice_ok: bool = buf[0] == 7u8 && buf[1] == 7u8 && buf[2] == 7u8 && buf[3] == 7u8;

    match single_eval && plain_then_block_ok && guarded_ok && slice_ok {
        true -> 42,
        _ -> 1
    }
}
"""

    neg_pat_type = rb"""
machine bad(x: u8) -> u8 {
    match x {
        2u32 -> { 1u8 },
        _ -> 0u8
    }
}
machine main() -> u8 { bad(2u8) }
"""

    neg_bool_subj = rb"""
machine bad(b: bool) -> u8 {
    match b {
        1 -> { 1u8 },
        _ -> 0u8
    }
}
machine main() -> u8 { bad(true) }
"""

    neg_arm_type = rb"""
machine bad(x: u8) -> u8 {
    match x {
        1u8 -> { 1u8 },
        2u8 -> { true },
        _ -> 0u8
    }
}
machine main() -> u8 { bad(1u8) }
"""

    neg_mut_mid = rb"""
machine bad(buf: @mutable [u8], i: u64, m: @mutable u64)
    requires i < m && m <= buf.length
{
    m = 0;
    buf[i] = 1u8;
}
machine main() -> u8 { mutable buf: [u8; 4]; mutable m: u64 = 2; bad(@mutable buf[..], 0, @mutable m); 0 }
"""

    neg_oob_eq = rb"""
machine bad(buf: @mutable [u8], i: u64, n: u64)
    requires i <= n && n <= buf.length
{
    buf[i] = 1u8;
}
machine main() -> u8 { mutable buf: [u8; 4]; bad(@mutable buf[..], 4, 4); 0 }
"""

    return (
        [
            ("block-armed-integer-match-and-mut-slice-chain",
             encode([("app", 0)], [], [(0, pos_src)], 0, b"main", paths=["main.omg"])[0], 42),
        ],
        [
            ("block-armed-integer-match-pattern-type-mismatch-refused",
             encode([("app", 0)], [], [(0, neg_pat_type)], 0, b"main", paths=["main.omg"])[0], 1),
            ("block-armed-boolean-subject-integer-pattern-refused",
             encode([("app", 0)], [], [(0, neg_bool_subj)], 0, b"main", paths=["main.omg"])[0], 1),
            ("block-armed-integer-match-arm-type-mismatch-refused",
             encode([("app", 0)], [], [(0, neg_arm_type)], 0, b"main", paths=["main.omg"])[0], 1),
            ("mut-slice-transitive-mutable-intermediate-refused",
             encode([("app", 0)], [], [(0, neg_mut_mid)], 0, b"main", paths=["main.omg"])[0], 2),
            ("mut-slice-transitive-off-by-one-refused",
             encode([("app", 0)], [], [(0, neg_oob_eq)], 0, b"main", paths=["main.omg"])[0], 2),
        ],
    )


def word_floor_and_wide_signed_i32_i64_cases():
    pos_src = rb"""
machine decode_i32(raw: u32) -> i32 {
    match raw < 2147483648u32 {
        true -> raw as i32,
        _ -> ((raw - 2147483648u32) as i32) - 2147483647i32 - 1i32
    }
}

machine decode_i64(raw: u64) -> i64 {
    match raw < 9223372036854775808u64 {
        true -> raw as i64,
        _ -> ((raw - 9223372036854775808u64) as i64) - 9223372036854775807i64 - 1i64
    }
}

machine encode_i64(value: i64) -> u64 {
    match value >= 0i64 {
        true -> value as u64,
        _ -> ((value + 9223372036854775807i64 + 1i64) as u64) + 9223372036854775808u64
    }
}

machine mul_i32_safe(a: i32, b: i32) -> i32
    requires a >= -46340 && a <= 46340 && b >= -46340 && b <= 46340
{
    a * b
}

machine main() -> u8 {
    let ok32: bool = decode_i32(0u32) == 0i32 &&
        decode_i32(2147483647u32) == 2147483647i32 &&
        decode_i32(2147483648u32) == -2147483648i32 &&
        decode_i32(4294967295u32) == -1i32;

    let ok64: bool = decode_i64(0u64) == 0i64 &&
        decode_i64(9223372036854775807u64) == 9223372036854775807i64 &&
        decode_i64(9223372036854775808u64) == -9223372036854775808i64 &&
        decode_i64(18446744073709551615u64) == -1i64;

    let ok_enc: bool = encode_i64(0i64) == 0u64 &&
        encode_i64(9223372036854775807i64) == 9223372036854775807u64 &&
        encode_i64(-9223372036854775808i64) == 9223372036854775808u64 &&
        encode_i64(-1i64) == 18446744073709551615u64;

    let ok_mul: bool = mul_i32_safe(46340i32, 46340i32) == 2147395600i32 &&
        mul_i32_safe(-46340i32, 46340i32) == -2147395600i32;

    match ok32 && ok64 && ok_enc && ok_mul {
        true -> 42,
        _ -> 1
    }
}
"""

    neg_u64_floor_oob = rb"""
machine bad(raw: u64) -> u64 {
    match raw < 9223372036854775807u64 {
        true -> 0u64,
        _ -> raw - 9223372036854775808u64
    }
}
machine main() -> u8 { let _: u64 = bad(9223372036854775807u64); 0 }
"""

    neg_u32_floor_oob = rb"""
machine bad(raw: u32) -> u32 {
    match raw < 2147483647u32 {
        true -> 0u32,
        _ -> raw - 2147483648u32
    }
}
machine main() -> u8 { let _: u32 = bad(2147483647u32); 0 }
"""

    neg_i64_add_max_nonneg = rb"""
machine bad(value: i64) -> i64 {
    match value <= 0i64 {
        true -> value + 9223372036854775807i64 + 1i64,
        _ -> 0i64
    }
}
machine main() -> u8 { let _: i64 = bad(0i64); 0 }
"""

    neg_i64_add_max_m1_cast = rb"""
machine bad(value: i64) -> u64 {
    match value >= 0i64 {
        true -> 0u64,
        _ -> (value + 9223372036854775806i64 + 1i64) as u64
    }
}
machine main() -> u8 { let _: u64 = bad(-9223372036854775808i64); 0 }
"""

    neg_i64_sub_max_sub_2 = rb"""
machine bad(raw: u64) -> i64 {
    match raw < 9223372036854775808u64 {
        true -> 0i64,
        _ -> ((raw - 9223372036854775808u64) as i64) - 9223372036854775807i64 - 2i64
    }
}
machine main() -> u8 { let _: i64 = bad(9223372036854775808u64); 0 }
"""

    neg_i32_mul_46341 = rb"""
machine bad(a: i32, b: i32) -> i32
    requires a >= -46341 && a <= 46341 && b >= -46341 && b <= 46341
{
    a * b
}
machine main() -> u8 { let _: i32 = bad(46341i32, 46341i32); 0 }
"""

    neg_i32_neg_min = rb"""
machine bad(x: i32) -> i32 {
    0i32 - x
}
machine main() -> u8 { let _: i32 = bad(-2147483648i32); 0 }
"""

    return (
        [
            ("word-floor-and-wide-signed-i32-i64",
             encode([("app", 0)], [], [(0, pos_src)], 0, b"main", paths=["main.omg"])[0], 42),
        ],
        [
            ("word-floor-u64-off-by-one-refused",
             encode([("app", 0)], [], [(0, neg_u64_floor_oob)], 0, b"main", paths=["main.omg"])[0], 2),
            ("word-floor-u32-off-by-one-refused",
             encode([("app", 0)], [], [(0, neg_u32_floor_oob)], 0, b"main", paths=["main.omg"])[0], 2),
            ("i64-add-max-nonneg-overflow-refused",
             encode([("app", 0)], [], [(0, neg_i64_add_max_nonneg)], 0, b"main", paths=["main.omg"])[0], 2),
            ("i64-add-max-minus-one-cast-u64-refused",
             encode([("app", 0)], [], [(0, neg_i64_add_max_m1_cast)], 0, b"main", paths=["main.omg"])[0], 2),
            ("i64-sub-max-sub-two-underflow-refused",
             encode([("app", 0)], [], [(0, neg_i64_sub_max_sub_2)], 0, b"main", paths=["main.omg"])[0], 2),
            ("i32-mul-exceeds-46340-refused",
             encode([("app", 0)], [], [(0, neg_i32_mul_46341)], 0, b"main", paths=["main.omg"])[0], 2),
            ("i32-negate-unguarded-min-refused",
             encode([("app", 0)], [], [(0, neg_i32_neg_min)], 0, b"main", paths=["main.omg"])[0], 2),
        ],
    )


def effectful_stable_guard_entry_ceiling_and_field_sum_cases():
    pos_src = rb"""
data OptWord [copy] {
    some: bool;
    val: u64;
}

data Pool {
    buf: [u32; 512];
    len: u64;
}

machine peek8(bytes: @[u8], pos: u64) -> OptWord
    requires pos <= bytes.length
{
    match pos < bytes.length && bytes.length - pos >= 8u64 {
        true -> OptWord { some: true, val: (bytes[pos] as u64) + 1u64 },
        _ -> OptWord { some: false, val: 0u64 }
    }
}

machine mix_word(h: u64, v: u64) -> u64 {
    (h ^ v) & 65535u64
}

machine hash_chunks(h: u64, bytes: @[u8], pos: u64) -> u64
    requires pos <= bytes.length
    terminates?
{
    let w: OptWord = peek8(bytes, pos);
    transition w.some && bytes.length - pos >= 8u64 {
        true -> hash_chunks(mix_word(h, w.val), bytes, pos + 8u64),
        _ -> h
    }
}

machine dedup_step(arr: @mutable [u32; 256], start: u64, end: u64, read_i: u64, write_i: u64) -> u64
    requires start < write_i && write_i <= read_i && read_i <= end && end <= 256u64
    terminates?
{
    transition read_i < end {
        true -> {
            let cur: u32 = arr[read_i];
            let prev: u32 = arr[write_i - 1u64];
            match cur == prev {
                true -> dedup_step(arr, start, end, read_i + 1u64, write_i),
                _ -> {
                    arr[write_i] = cur;
                    dedup_step(arr, start, end, read_i + 1u64, write_i + 1u64)
                }
            }
        },
        _ -> write_i
    }
}

machine append_pool(ws: @mutable Pool, src: @[u32]) -> u32
    terminates?
{
    transition ws.len <= 512u64 && src.length <= 512u64 - ws.len {
        true -> do_append(ws, src),
        _ -> 0u32
    }

    machine do_append(ws: @mutable Pool, src: @[u32]) -> u32
        requires ws.len <= 512u64 && src.length <= 512u64 - ws.len
        terminates?
    {
        let start: u64 = ws.len;
        copy_items(ws, src, start, 0u64);
        let end: u64 = start + src.length;
        ws.len = end;
        end as u32
    }

    machine copy_items(ws: @mutable Pool, src: @[u32], base: u64, i: u64)
        requires base <= 512u64 && src.length <= 512u64 - base && i <= src.length
        terminates?
    {
        transition i < src.length {
            true -> {
                ws.buf[base + i] = src[i];
                copy_items(ws, src, base, i + 1u64)
            },
            _ -> {}
        }
    }
}

machine main() -> u8
    terminates?
{
    mutable raw: [u8; 16];
    raw[0] = 3u8; raw[7] = 4u8; raw[8] = 5u8; raw[15] = 6u8;
    let h: u64 = hash_chunks(0u64, @raw[0..16], 0u64);

    mutable arr: [u32; 256];
    arr[0] = 10u32; arr[1] = 10u32; arr[2] = 20u32; arr[3] = 20u32; arr[4] = 30u32;
    let unique: u64 = dedup_step(@mutable arr, 0u64, 5u64, 1u64, 1u64);

    mutable pool: Pool;
    pool.len = 2u64;
    mutable items: [u32; 3];
    items[0] = 7u32; items[1] = 8u32; items[2] = 9u32;
    let new_len: u32 = append_pool(@mutable pool, @items[0..3]);

    match h == (4u64 ^ 6u64) && unique == 3u64 && arr[1] == 20u32 && arr[2] == 30u32 &&
        new_len == 5u32 && pool.len == 5u64 && pool.buf[4] == 9u32 {
        true -> 42,
        _ -> 1
    }
}
"""

    neg_effectful_volatile = rb"""
machine bump(x: @mutable u64) -> u64 {
    x = 20u64;
    1u64
}
machine take_small(v: u64, x: u64) -> u64
    requires x < 10u64
{
    v + x
}
machine bad(x: @mutable u64) -> u64
    terminates?
{
    transition x < 10u64 && true {
        true -> take_small(bump(x), x),
        _ -> 0u64
    }
}
machine main() -> u8 terminates? { mutable x: u64 = 3u64; let _: u64 = bad(@mutable x); 0 }
"""

    neg_effectful_disjunction = rb"""
data OptWord [copy] { some: bool; val: u64; }
machine mix(h: u64, v: u64) -> u64 { (h ^ v) & 255u64 }
machine bad(h: u64, bytes: @[u8], pos: u64, w: OptWord) -> u64
    requires pos <= bytes.length
    terminates?
{
    transition w.some || bytes.length - pos >= 8u64 {
        true -> bad(mix(h, w.val), bytes, pos + 8u64, OptWord { some: false, val: 0u64 }),
        _ -> h
    }
}
machine main() -> u8 terminates? { mutable raw: [u8; 4]; let _: u64 = bad(0u64, @raw[0..4], 0u64, OptWord { some: true, val: 1u64 }); 0 }
"""

    neg_entry_guard_oob = rb"""
machine bad(arr: @mutable [u32; 256], start: u64, end: u64, read_i: u64, write_i: u64) -> u32
    requires start < write_i && write_i <= read_i && read_i <= end && end <= 256u64
{
    match read_i <= end {
        true -> arr[write_i],
        _ -> 0u32
    }
}
machine main() -> u8 { mutable arr: [u32; 256]; let _: u32 = bad(@mutable arr, 0u64, 256u64, 256u64, 256u64); 0 }
"""

    neg_field_sum_oob = rb"""
data Pool { buf: [u32; 512]; len: u64; }
machine need(ws: @mutable Pool, src: @[u32]) -> u32
    requires ws.len <= 512u64 && src.length <= 512u64 - ws.len
{
    let end: u64 = ws.len + src.length;
    end as u32
}
machine bad(ws: @mutable Pool, src: @[u32]) -> u32
    terminates?
{
    transition ws.len <= 512u64 && src.length <= 513u64 - ws.len {
        true -> need(ws, src),
        _ -> 0u32
    }
}
machine main() -> u8 terminates? { mutable p: Pool; mutable s: [u32; 1]; let _: u32 = bad(@mutable p, @s[0..1]); 0 }
"""

    neg_field_sum_mutated = rb"""
data Pool { buf: [u32; 512]; len: u64; }
machine bad(ws: @mutable Pool, src: @[u32]) -> u32
    requires ws.len <= 512u64 && src.length <= 512u64 - ws.len
{
    ws.len = ws.len + 1u64;
    let start: u64 = ws.len;
    let end: u64 = start + src.length;
    end as u32
}
machine main() -> u8 { mutable p: Pool; mutable s: [u32; 1]; let _: u32 = bad(@mutable p, @s[0..1]); 0 }
"""

    neg_field_sum_mutable_snap = rb"""
data Pool { buf: [u32; 512]; len: u64; }
machine touch(ws: @mutable Pool) { ws.len = 0u64; }
machine bad(ws: @mutable Pool, src: @[u32]) -> u32
    requires ws.len <= 512u64 && src.length <= 512u64 - ws.len
{
    mutable start: u64 = ws.len;
    start = 512u64;
    touch(ws);
    let end: u64 = start + src.length;
    end as u32
}
machine main() -> u8 { mutable p: Pool; mutable s: [u32; 1]; let _: u32 = bad(@mutable p, @s[0..1]); 0 }
"""

    neg_field_sum_effectful = rb"""
data Pool { buf: [u32; 512]; len: u64; }
machine bump(x: u64) -> u64 { x }
machine need(ws: @mutable Pool, src: @[u32], tag: u64) -> u64
    requires ws.len <= 512u64 && src.length <= 512u64 - ws.len
{
    tag
}
machine bad(ws: @mutable Pool, src: @[u32]) -> u64
    terminates?
{
    transition ws.len <= 512u64 && src.length <= 512u64 - ws.len {
        true -> need(ws, src, bump(1u64)),
        _ -> 0u64
    }
}
machine main() -> u8 terminates? { mutable p: Pool; mutable s: [u32; 1]; let _: u64 = bad(@mutable p, @s[0..1]); 0 }
"""

    return (
        [
            ("effectful-stable-guard-entry-ceiling-and-field-sum",
             encode([("app", 0)], [], [(0, pos_src)], 0, b"main", paths=["main.omg"])[0], 42),
        ],
        [
            ("effectful-volatile-guard-conjunct-refused",
             encode([("app", 0)], [], [(0, neg_effectful_volatile)], 0, b"main", paths=["main.omg"])[0], 2),
            ("effectful-disjunction-guard-refused",
             encode([("app", 0)], [], [(0, neg_effectful_disjunction)], 0, b"main", paths=["main.omg"])[0], 2),
            ("entry-guard-ceiling-off-by-one-refused",
             encode([("app", 0)], [], [(0, neg_entry_guard_oob)], 0, b"main", paths=["main.omg"])[0], 2),
            ("field-sum-ceiling-off-by-one-refused",
             encode([("app", 0)], [], [(0, neg_field_sum_oob)], 0, b"main", paths=["main.omg"])[0], 2),
            ("field-sum-mutated-before-snapshot-refused",
             encode([("app", 0)], [], [(0, neg_field_sum_mutated)], 0, b"main", paths=["main.omg"])[0], 2),
            ("field-sum-mutable-snapshot-refused",
             encode([("app", 0)], [], [(0, neg_field_sum_mutable_snap)], 0, b"main", paths=["main.omg"])[0], 2),
            ("field-sum-effectful-sibling-refused",
             encode([("app", 0)], [], [(0, neg_field_sum_effectful)], 0, b"main", paths=["main.omg"])[0], 2),
        ],
    )


def nested_match_arm_and_unsigned_midpoint_cases():
    pos_src = rb"""
data SetBuf {
    len: u64;
    spilled: bool;
    items: [u64; 256];
    buckets: [u32; 64];
}

machine spill_only(s: @mutable SetBuf) {
    s.buckets[0] = 1u32;
    s.spilled = true;
}

machine insert_nested(s: @mutable SetBuf, val: u64) -> bool {
    match s.len >= 256u64 {
        true -> false,
        _ -> {
            match !s.spilled {
                true -> spill_only(s),
                _ -> {}
            };
            let idx: u64 = s.len;
            match s.spilled {
                true -> {
                    s.items[idx] = val;
                    s.len = idx + 1u64;
                    true
                },
                _ -> false
            }
        }
    }
}

machine bsearch_u64(arr: @[u64; 256], target: u64, lo: u64, hi: u64) -> bool
    requires lo <= hi && hi <= 256u64
    terminates?
{
    transition lo < hi {
        true -> {
            let mid: u64 = lo + ((hi - lo) / 2u64);
            let v: u64 = arr[mid];
            match v == target {
                true -> true,
                _ -> match v < target {
                    true -> bsearch_u64(arr, target, mid + 1u64, hi),
                    _ -> bsearch_u64(arr, target, lo, mid)
                }
            }
        },
        _ -> false
    }
}

machine bsearch_u32_shr(arr: @[u64; 256], target: u64, lo: u32, hi: u32) -> bool
    requires lo <= hi && hi <= 256u32
    terminates?
{
    transition lo < hi {
        true -> {
            let mid: u32 = lo + ((hi - lo) >> 1u32);
            let v: u64 = arr[mid as u64];
            match v == target {
                true -> true,
                _ -> match v < target {
                    true -> bsearch_u32_shr(arr, target, mid + 1u32, hi),
                    _ -> bsearch_u32_shr(arr, target, lo, mid)
                }
            }
        },
        _ -> false
    }
}

machine unbounded_mid_step(lo: u64, hi: u64) -> u64
    requires lo < hi
{
    let mid: u64 = lo + ((hi - lo) / 2u64);
    hi - (mid + 1u64)
}

machine mid_u32_incl(lo: u32, hi: u32) -> u32
    requires lo <= hi
{
    lo + ((hi - lo) / 2u32)
}

machine main() -> u8
    terminates?
{
    mutable sb: SetBuf;
    sb.len = 0u64;
    sb.spilled = false;
    let ok1: bool = insert_nested(@mutable sb, 10u64);
    let ok2: bool = insert_nested(@mutable sb, 20u64);
    let ok3: bool = insert_nested(@mutable sb, 30u64);
    let f1: bool = bsearch_u64(@sb.items, 20u64, 0u64, 3u64);
    let f2: bool = !bsearch_u64(@sb.items, 25u64, 0u64, 3u64);
    let f3: bool = bsearch_u32_shr(@sb.items, 30u64, 0u32, 3u32);
    let rem: u64 = unbounded_mid_step(10u64, 20u64);
    let m32: u32 = mid_u32_incl(100u32, 200u32);
    match ok1 && ok2 && ok3 && sb.len == 3u64 && f1 && f2 && f3 && rem == 4u64 && m32 == 150u32 {
        true -> 42,
        _ -> 1
    }
}
"""

    neg_nested_assign = rb"""
data SetBuf { len: u64; spilled: bool; items: [u64; 256]; }
machine bad(s: @mutable SetBuf, val: u64) -> bool {
    match s.len >= 256u64 {
        true -> false,
        _ -> {
            match !s.spilled {
                true -> { s.len = 256u64; },
                _ -> {}
            };
            let idx: u64 = s.len;
            s.items[idx] = val;
            true
        }
    }
}
machine main() -> u8 { mutable s: SetBuf; let _: bool = bad(@mutable s, 1u64); 0 }
"""

    neg_nested_call_clobber = rb"""
data SetBuf { len: u64; spilled: bool; items: [u64; 256]; }
machine clobber(s: @mutable SetBuf) { s.len = 256u64; }
machine bad(s: @mutable SetBuf, val: u64) -> bool {
    match s.len >= 256u64 {
        true -> false,
        _ -> {
            match !s.spilled {
                true -> clobber(s),
                _ -> {}
            };
            let idx: u64 = s.len;
            s.items[idx] = val;
            true
        }
    }
}
machine main() -> u8 { mutable s: SetBuf; let _: bool = bad(@mutable s, 1u64); 0 }
"""

    neg_mid_div_one = rb"""
machine bad(arr: @[u64; 256], lo: u64, hi: u64) -> u64
    requires lo < hi && hi <= 256u64
{
    let mid: u64 = lo + ((hi - lo) / 1u64);
    arr[mid]
}
machine main() -> u8 { mutable a: [u64; 256]; let _: u64 = bad(@a, 0u64, 256u64); 0 }
"""

    neg_mid_shr_zero = rb"""
machine need_le(a: u64, b: u64) -> u64 requires a <= b { b - a }
machine bad(lo: u64, hi: u64) -> u64
    requires lo < hi && hi <= 256u64
{
    let mid: u64 = lo + ((hi - lo) >> 0u64);
    need_le(mid + 1u64, hi)
}
machine main() -> u8 { let _: u64 = bad(0u64, 10u64); 0 }
"""

    neg_mid_inclusive_oob = rb"""
machine bad(arr: @[u64; 256], lo: u64, hi: u64) -> u64
    requires lo <= hi && hi <= 256u64
{
    let mid: u64 = lo + ((hi - lo) / 2u64);
    arr[mid]
}
machine main() -> u8 { mutable a: [u64; 256]; let _: u64 = bad(@a, 256u64, 256u64); 0 }
"""

    neg_mid_wrong_base = rb"""
machine bad(lo: u64, hi: u64, other: u64) -> u64
    requires other <= hi && lo <= hi
{
    lo + ((hi - other) / 2u64)
}
machine main() -> u8 { let _: u64 = bad(1u64, 2u64, 0u64); 0 }
"""

    neg_mid_mutated_hi = rb"""
machine need_le(a: u64, b: u64) -> u64 requires a <= b { b - a }
machine bad(lo: u64) -> u64
    requires lo < 10u64
{
    mutable hi: u64 = 10u64;
    let mid: u64 = lo + ((hi - lo) / 2u64);
    hi = 0u64;
    need_le(mid + 1u64, hi)
}
machine main() -> u8 { let _: u64 = bad(0u64); 0 }
"""

    return (
        [
            ("nested-match-arm-and-unsigned-midpoint",
             encode([("app", 0)], [], [(0, pos_src)], 0, b"main", paths=["main.omg"])[0], 42),
        ],
        [
            ("nested-match-inner-arm-mutates-field-refused",
             encode([("app", 0)], [], [(0, neg_nested_assign)], 0, b"main", paths=["main.omg"])[0], 2),
            ("nested-match-inner-call-clobbers-field-refused",
             encode([("app", 0)], [], [(0, neg_nested_call_clobber)], 0, b"main", paths=["main.omg"])[0], 2),
            ("midpoint-divisor-one-index-oob-refused",
             encode([("app", 0)], [], [(0, neg_mid_div_one)], 0, b"main", paths=["main.omg"])[0], 2),
            ("midpoint-shift-zero-step-oob-refused",
             encode([("app", 0)], [], [(0, neg_mid_shr_zero)], 0, b"main", paths=["main.omg"])[0], 2),
            ("midpoint-inclusive-lo-hi-index-oob-refused",
             encode([("app", 0)], [], [(0, neg_mid_inclusive_oob)], 0, b"main", paths=["main.omg"])[0], 2),
            ("midpoint-wrong-subtrahend-refused",
             encode([("app", 0)], [], [(0, neg_mid_wrong_base)], 0, b"main", paths=["main.omg"])[0], 2),
            ("midpoint-mutated-hi-after-snapshot-refused",
             encode([("app", 0)], [], [(0, neg_mid_mutated_hi)], 0, b"main", paths=["main.omg"])[0], 2),
        ],
    )


def clamped_match_ceiling_flipped_entry_and_subrange_order_cases():
    consts_src = b"public const CAP: u64 = 256u64;\n"

    pos_src = rb"""
use consts.omg as c;

data Set [copy] {
    items: [u64; 256];
    len: u64;
}

data Span [copy] {
    start: u64;
    count: u64;
}

machine need_len_le(a: @[u32], b: @[u8]) -> u64
    requires a.length <= b.length
{
    a.length
}

machine check_flipped_and_subrange(
    buf: @[u32],
    dst: @[u8],
    x: u64,
    tag: u64,
    n: u64
) -> u64
    requires |c|::CAP <= buf.length && |c|::CAP <= dst.length && 10u64 <= x && x <= 100u64 && 42u64 == tag && n <= |c|::CAP
{
    let a: u64 = need_len_le(@buf[0u64..n], dst);
    let b: u64 = x - 10u64;
    match a <= 256u64 {
        true -> a + b + (tag - 42u64),
        _ -> 0u64
    }
}

machine find_with_clamps(s: @Set, pos: u64) -> u64 {
    let n: u64 = match s.len <= 256u64 {
        true -> s.len,
        _ -> 256u64
    };
    let m: u64 = match s.len >= 256u64 {
        true -> 256u64,
        _ -> s.len
    };
    let k: u64 = match s.len < 256u64 {
        true -> s.len,
        _ -> 255u64
    };
    let v1: u64 = match pos < n && s.items[pos] == 10u64 {
        true -> 20u64,
        _ -> 0u64
    };
    let v2: u64 = match pos < m && s.items[pos] == 10u64 {
        true -> 12u64,
        _ -> 0u64
    };
    let v3: u64 = match s.items[k] == 5u64 {
        true -> 5u64,
        _ -> 0u64
    };
    v1 + v2 + v3
}

machine scan_span(span: Span, off: u64) -> u64
    requires off <= span.count
    terminates?
{
    transition off < span.count {
        true -> scan_span(span, off + 1u64),
        _ -> off
    }
}

machine main() -> u8 terminates? {
    mutable s: Set;
    s.len = 2u64;
    s.items[0] = 10u64;
    s.items[2] = 5u64;
    let r1: u64 = find_with_clamps(@s, 0u64);
    mutable buf: [u32; 256];
    mutable dst: [u8; 256];
    let r2: u64 = check_flipped_and_subrange(@buf[..], @dst[..], 12u64, 42u64, 3u64);
    let sp: Span = Span { start: 1u64, count: 0u64 };
    let r3: u64 = scan_span(sp, 0u64);
    match r1 == 37u64 && r2 == 5u64 && r3 == 0u64 {
        true -> 42u8,
        _ -> 1u8
    }
}
"""

    neg_fallback_too_large = rb"""
data Set [copy] { items: [u64; 256]; len: u64; }
machine bad(s: @Set, pos: u64) -> u64 {
    let n: u64 = match s.len <= 256u64 { true -> s.len, _ -> 257u64 };
    match pos < n && s.items[pos] == 1u64 { true -> 1u64, _ -> 0u64 }
}
machine main() -> u8 { mutable s: Set; let _: u64 = bad(@s, 0u64); 0 }
"""

    neg_guard_too_large = rb"""
data Set [copy] { items: [u64; 256]; len: u64; }
machine bad(s: @Set, pos: u64) -> u64 {
    let n: u64 = match s.len <= 257u64 { true -> s.len, _ -> 256u64 };
    match pos < n && s.items[pos] == 1u64 { true -> 1u64, _ -> 0u64 }
}
machine main() -> u8 { mutable s: Set; let _: u64 = bad(@s, 0u64); 0 }
"""

    neg_mutable_clamp = rb"""
data Set [copy] { items: [u64; 256]; len: u64; }
machine bad(s: @Set, pos: u64) -> u64 {
    mutable n: u64 = match s.len <= 256u64 { true -> s.len, _ -> 256u64 };
    match pos < n && s.items[pos] == 1u64 { true -> 1u64, _ -> 0u64 }
}
machine main() -> u8 { mutable s: Set; let _: u64 = bad(@s, 0u64); 0 }
"""

    neg_inclusive_index = rb"""
data Set [copy] { items: [u64; 256]; len: u64; }
machine bad(s: @Set, pos: u64) -> u64 {
    let n: u64 = match s.len <= 256u64 { true -> s.len, _ -> 256u64 };
    match pos <= n && s.items[pos] == 1u64 { true -> 1u64, _ -> 0u64 }
}
machine main() -> u8 { mutable s: Set; let _: u64 = bad(@s, 0u64); 0 }
"""

    neg_flipped_short = rb"""
use consts.omg as c;
machine need_cap(buf: @[u32]) -> u64 requires |c|::CAP <= buf.length { buf.length }
machine main() -> u8 { mutable b: [u32; 255]; let _: u64 = need_cap(@b[..]); 0 }
"""

    neg_subrange_too_long = rb"""
machine need_len_le(a: @[u32], b: @[u8]) -> u64 requires a.length <= b.length { a.length }
machine bad(buf: @[u32], dst: @[u8], n: u64) -> u64
    requires 257u64 <= buf.length && 256u64 <= dst.length && n <= 257u64
{
    need_len_le(@buf[0u64..n], dst)
}
machine main() -> u8 { mutable b: [u32; 257]; mutable d: [u8; 256]; let _: u64 = bad(@b[..], @d[..], 257u64); 0 }
"""

    neg_by_value_field_oob = rb"""
data Span [copy] { start: u64; count: u64; }
machine scan(span: Span, off: u64) -> u64
    requires off <= span.count
    terminates?
{
    transition off <= span.count {
        true -> scan(span, off + 1u64),
        _ -> off
    }
}
machine main() -> u8 terminates? { let s: Span = Span { start: 0u64, count: 0u64 }; let _: u64 = scan(s, 0u64); 0 }
"""

    return (
        [
            ("clamped-match-ceiling-flipped-entry-and-subrange-order",
             encode([("app", 1)], [], [(0, pos_src), (0, consts_src)], 0, b"main", paths=["main.omg", "consts.omg"])[0], 42),
        ],
        [
            ("clamped-match-fallback-too-large-refused",
             encode([("app", 0)], [], [(0, neg_fallback_too_large)], 0, b"main", paths=["main.omg"])[0], 2),
            ("clamped-match-guard-too-large-refused",
             encode([("app", 0)], [], [(0, neg_guard_too_large)], 0, b"main", paths=["main.omg"])[0], 2),
            ("clamped-match-mutable-local-refused",
             encode([("app", 0)], [], [(0, neg_mutable_clamp)], 0, b"main", paths=["main.omg"])[0], 2),
            ("clamped-match-inclusive-index-refused",
             encode([("app", 0)], [], [(0, neg_inclusive_index)], 0, b"main", paths=["main.omg"])[0], 2),
            ("flipped-const-slice-length-short-refused",
             encode([("app", 1)], [], [(0, neg_flipped_short), (0, consts_src)], 0, b"main", paths=["main.omg", "consts.omg"])[0], 2),
            ("subrange-length-exceeds-target-refused",
             encode([("app", 0)], [], [(0, neg_subrange_too_long)], 0, b"main", paths=["main.omg"])[0], 2),
            ("by-value-record-field-order-off-by-one-refused",
             encode([("app", 0)], [], [(0, neg_by_value_field_oob)], 0, b"main", paths=["main.omg"])[0], 2),
        ],
    )


def u32_field_order_soundness_and_forward_helper_cases():
    pos_src = rb"""
data Span [copy] {
    start: u32;
    count: u32;
}

data Ws {
    a: u64;
    arr: [u32; 4];
    c: u64;
}

machine scan_direct(span: Span, off: u32) -> u32
    requires off <= span.count
    terminates?
{
    transition off < span.count {
        true -> scan_direct(span, off + 1u32),
        _ -> off
    }
}

machine scan_block(span: Span, off: u32) -> u32
    requires off <= span.count
    terminates?
{
    transition off < span.count {
        true -> {
            let _: u32 = off;
            scan_block(span, off + 1u32)
        },
        _ -> off
    }
}

machine span_rem(span: Span, off: u32) -> u32 {
    match off <= span.count {
        true -> {
            let rem: u32 = span.count - off;
            rem
        },
        _ -> 0u32
    }
}

machine need_le16(x: u64) -> u64 requires x <= 16 { x }

machine guarded_mut_and_fwd_helper(ws: @mutable Ws) -> u64 {
    match ws.a < 64u64 && ws.c <= 16u64 {
        true -> inner(ws),
        _ -> 0u64
    }

    machine inner(ws: @mutable Ws) -> u64
        requires ws.a < 64 && ws.c <= 16
    {
        write_a(ws);
        let d: u64 = ws.c;
        need_le16(d)
    }

    machine write_a(ws: @mutable Ws) {
        ws.a = 10u64;
    }
}

machine main() -> u8 terminates? {
    let sp: Span = Span { start: 0u32, count: 5u32 };
    let r1: u32 = scan_direct(sp, 0u32);
    let r2: u32 = scan_block(sp, 0u32);
    let r3: u32 = span_rem(sp, 2u32);
    mutable ws: Ws;
    ws.a = 1u64;
    ws.c = 12u64;
    let r4: u64 = guarded_mut_and_fwd_helper(@mutable ws);
    match r1 == 5u32 && r2 == 5u32 && r3 == 3u32 && r4 == 12u64 && ws.a == 10u64 {
        true -> 42u8,
        _ -> 1u8
    }
}
"""

    neg_off8_top_clobber = rb"""
data Ws { a: u64; b: u64; }
machine need_le(x: u64) -> u64 requires x <= 16 { x }
machine clobber_b(ws: @mutable Ws) { ws.b = 99u64; }
machine outer(ws: @mutable Ws) -> u64 requires ws.b <= 16 {
    clobber_b(ws);
    let d: u64 = ws.b;
    need_le(d)
}
machine main() -> u8 { mutable ws: Ws; let _: u64 = match ws.b <= 16u64 { true -> outer(@mutable ws), _ -> 0u64 }; 0 }
"""

    neg_off8_direct_assign = rb"""
data Ws { a: u64; b: u64; }
machine need_le(x: u64) -> u64 requires x <= 16 { x }
machine outer(ws: @mutable Ws) -> u64 requires ws.b <= 16 {
    ws.b = 99u64;
    let d: u64 = ws.b;
    need_le(d)
}
machine main() -> u8 { mutable ws: Ws; let _: u64 = match ws.b <= 16u64 { true -> outer(@mutable ws), _ -> 0u64 }; 0 }
"""

    neg_off8_effectful_sibling = rb"""
data Ws { a: u64; b: u64; }
machine touch(v: u64) -> u64 { v }
machine need_b(ws: @mutable Ws, tag: u64) -> u64 requires ws.b <= 16 { tag }
machine bad(ws: @mutable Ws) -> u64 {
    match ws.b <= 16u64 {
        true -> need_b(ws, touch(1u64)),
        _ -> 0u64
    }
}
machine main() -> u8 { mutable ws: Ws; let _: u64 = bad(@mutable ws); 0 }
"""

    neg_u32_from_u64_bound = rb"""
machine bad(x: u32, lim: u64) -> u32 {
    match (x as u64) < lim {
        true -> x + 1u32,
        _ -> x
    }
}
machine main() -> u8 { let _: u32 = bad(4294967295u32, 5000000000u64); 0 }
"""

    neg_u32_field_inclusive = rb"""
data Span [copy] { start: u32; count: u32; }
machine scan(span: Span, off: u32) -> u32
    requires off <= span.count
    terminates?
{
    transition off <= span.count {
        true -> scan(span, off + 1u32),
        _ -> off
    }
}
machine main() -> u8 terminates? { let s: Span = Span { start: 0u32, count: 0u32 }; let _: u32 = scan(s, 0u32); 0 }
"""

    neg_stmt_match_mut_field_sub = rb"""
data Span [copy] { start: u32; count: u32; }
machine clobber(s: @mutable Span) { s.count = 0u32; }
machine bad(s: @mutable Span, off: u32) -> u32 {
    match off <= s.count {
        true -> {
            clobber(s);
            s.count - off
        },
        _ -> 0u32
    }
}
machine main() -> u8 { mutable s: Span; s.count = 5u32; let _: u32 = bad(@mutable s, 2u32); 0 }
"""

    neg_fwd_helper_clobber = rb"""
data Ws { a: u64; arr: [u32; 4]; c: u64; }
machine need_le(x: u64) -> u64 requires x <= 16 { x }
machine outer(ws: @mutable Ws) -> u64 requires ws.c <= 16 {
    clobber_c(ws);
    let d: u64 = ws.c;
    need_le(d)
    machine clobber_c(ws: @mutable Ws) { ws.c = 99u64; }
}
machine main() -> u8 { mutable ws: Ws; let _: u64 = match ws.c <= 16u64 { true -> outer(@mutable ws), _ -> 0u64 }; 0 }
"""

    neg_mut_match_impure_arg = rb"""
data Ws { a: u64; b: u64; }
machine touch(v: u64) -> u64 { v }
machine bad(ws: @mutable Ws) -> u64 {
    match ws.a < 64u64 {
        true -> inner(ws, touch(1u64)),
        _ -> 0u64
    }
    machine inner(ws: @mutable Ws, tag: u64) -> u64 requires ws.a < 64 { tag }
}
machine main() -> u8 { mutable ws: Ws; let _: u64 = bad(@mutable ws); 0 }
"""

    neg_mut_match_sibling_impure = rb"""
data Pair [copy] { head: u32; argc: u32; }
machine clobber(p: @mutable Pair) -> u32 { p.argc = 0u32; 1u32 }
machine sub_u(a: u32, b: u32) -> u32 requires a >= b { a - b }
machine add_u(a: u32, b: u32) -> u32 requires a <= 100u32 && b <= 100u32 { a + b }
machine main() -> u8 {
    mutable p: Pair = Pair { head: 1u32, argc: 10u32 };
    let r: u32 = match p.argc >= 4u32 && p.argc <= 50u32 {
        true -> add_u(clobber(@mutable p), sub_u(p.argc, 4u32)),
        _ -> 0u32
    };
    match r == 0u32 { true -> 42, _ -> 1 }
}
"""

    return (
        [
            ("u32-field-order-soundness-and-forward-helper",
             encode([("app", 0)], [], [(0, pos_src)], 0, b"main", paths=["main.omg"])[0], 42),
        ],
        [
            ("mutable-record-offset8-top-clobber-refused",
             encode([("app", 0)], [], [(0, neg_off8_top_clobber)], 0, b"main", paths=["main.omg"])[0], 2),
            ("mutable-record-offset8-direct-assign-refused",
             encode([("app", 0)], [], [(0, neg_off8_direct_assign)], 0, b"main", paths=["main.omg"])[0], 2),
            ("mutable-record-offset8-effectful-sibling-refused",
             encode([("app", 0)], [], [(0, neg_off8_effectful_sibling)], 0, b"main", paths=["main.omg"])[0], 2),
            ("u32-successor-from-u64-bound-refused",
             encode([("app", 0)], [], [(0, neg_u32_from_u64_bound)], 0, b"main", paths=["main.omg"])[0], 2),
            ("u32-field-order-inclusive-refused",
             encode([("app", 0)], [], [(0, neg_u32_field_inclusive)], 0, b"main", paths=["main.omg"])[0], 2),
            ("stmt-match-mutable-record-field-sub-refused",
             encode([("app", 0)], [], [(0, neg_stmt_match_mut_field_sub)], 0, b"main", paths=["main.omg"])[0], 2),
            ("forward-helper-clobbers-same-field-refused",
             encode([("app", 0)], [], [(0, neg_fwd_helper_clobber)], 0, b"main", paths=["main.omg"])[0], 2),
            ("pure-arg-mut-match-call-impure-arg-refused",
             encode([("app", 0)], [], [(0, neg_mut_match_impure_arg)], 0, b"main", paths=["main.omg"])[0], 2),
            ("pure-arg-mut-match-call-sibling-impure-refused",
             encode([("app", 0)], [], [(0, neg_mut_match_sibling_impure)], 0, b"main", paths=["main.omg"])[0], 2),
        ],
    )


def cast_sub_indexed_u32_and_recursive_fwd_helper_cases():
    pos_src = rb"""
const MAX_SLOTS: u64 = 16u64;

data Arena {
    occ: [bool; 16];
    gens: [u32; 16];
    arr: [u32; 4];
    c: u64;
}

data Span [copy] {
    start: u64;
    end: u64;
}

machine touch(v: u64) -> u64 { v }

// 1. Cast-subtraction ceiling in a statement match (`((ai - 1u32) as u64) < MAX_SLOTS`)
//    + 2. Guarded indexed u32 increment (`gens[idx] < u32::MAX -> gens[idx] + 1u32`).
machine alloc_and_bump(a: @mutable Arena, ai: u32) -> u32 {
    match ai >= 1u32 && ((ai - 1u32) as u64) < MAX_SLOTS {
        true -> {
            let idx: u64 = (ai - 1u32) as u64;
            a.occ[idx] = true;
            let next_g: u32 = match a.gens[idx] < 4294967295u32 {
                true -> a.gens[idx] + 1u32,
                _ -> 1u32
            };
            a.gens[idx] = next_g;
            next_g
        },
        _ -> 0u32
    }
}

// 3. Field-to-field PlaceOrder in a statement match surviving an impure short-circuit LHS.
machine span_len_ge4(span: Span) -> u64 {
    match span.start <= span.end {
        true -> {
            let x: u64 = match touch(0u64) == 0u64 && span.end - span.start >= 4u64 {
                true -> span.end - span.start,
                _ -> 0u64
            };
            x
        },
        _ -> 0u64
    }
}

// 4. Forward-declared recursive transition-block sibling helper writing a disjoint array field.
machine fill_and_read(a: @mutable Arena) -> u64
    requires a.c <= 16u64
    terminates?
{
    fill(a, 0u64);
    a.c + (a.arr[2] as u64)

    machine fill(a: @mutable Arena, i: u64)
        requires i <= 3u64
        terminates?
    {
        transition i < 3u64 {
            true -> {
                a.arr[i] = 10u32;
                fill(a, i + 1u64)
            },
            _ -> {}
        }
    }
}

machine main() -> u8
    terminates?
{
    mutable a: Arena;
    a.gens[2] = 20u32;
    a.c = 5u64;
    let g: u32 = alloc_and_bump(@mutable a, 3u32);
    let d: u64 = span_len_ge4(Span { start: 10u64, end: 16u64 });
    let r: u64 = match a.c <= 16u64 {
        true -> fill_and_read(@mutable a),
        _ -> 0u64
    };
    // g = 21, d = 6, r = 5 + 10 = 15 => 21 + 6 + 15 = 42
    match g == 21u32 && d == 6u64 && r == 15u64 && a.occ[2] {
        true -> 42u8,
        _ -> 1u8
    }
}
"""

    neg_cast_sub_inclusive = rb"""
const MAX_SLOTS: u64 = 16u64;
data Arena { occ: [bool; 16]; }
machine bad(a: @mutable Arena, ai: u32) -> u64 {
    match ai >= 1u32 && ((ai - 1u32) as u64) <= MAX_SLOTS {
        true -> {
            let idx: u64 = (ai - 1u32) as u64;
            a.occ[idx] = true;
            idx
        },
        _ -> 0u64
    }
}
machine main() -> u8 { mutable a: Arena; let _: u64 = bad(@mutable a, 17u32); 0 }
"""

    neg_cast_sub_mut_clobbered = rb"""
const MAX_SLOTS: u64 = 16u64;
data Arena { occ: [bool; 16]; }
machine bad(a: @mutable Arena, start: u32) -> u64 {
    mutable ai: u32 = start;
    match ai >= 1u32 && ((ai - 1u32) as u64) < MAX_SLOTS {
        true -> {
            ai = 100u32;
            let idx: u64 = (ai - 1u32) as u64;
            a.occ[idx] = true;
            idx
        },
        _ -> 0u64
    }
}
machine main() -> u8 { mutable a: Arena; let _: u64 = bad(@mutable a, 1u32); 0 }
"""

    neg_cast_sub_narrowing = rb"""
data Arena { occ: [bool; 16]; }
machine bad(a: @mutable Arena, x: u32) -> u64 {
    match (x as u8) < 16u8 {
        true -> {
            let idx: u64 = x as u64;
            a.occ[idx] = true;
            idx
        },
        _ -> 0u64
    }
}
machine main() -> u8 { mutable a: Arena; let _: u64 = bad(@mutable a, 256u32); 0 }
"""

    neg_indexed_u32_inclusive = rb"""
data Arena { gens: [u32; 16]; }
machine bad(a: @mutable Arena, idx: u64) -> u32 requires idx < 16u64 {
    match a.gens[idx] <= 4294967295u32 {
        true -> a.gens[idx] + 1u32,
        _ -> 1u32
    }
}
machine main() -> u8 { mutable a: Arena; let _: u32 = bad(@mutable a, 0u64); 0 }
"""

    neg_indexed_u32_diff_index = rb"""
data Arena { gens: [u32; 16]; }
machine bad(a: @mutable Arena, idx: u64, other: u64) -> u32 requires idx < 16u64 && other < 16u64 {
    match a.gens[idx] < 4294967295u32 {
        true -> a.gens[other] + 1u32,
        _ -> 1u32
    }
}
machine main() -> u8 { mutable a: Arena; let _: u32 = bad(@mutable a, 0u64, 1u64); 0 }
"""

    neg_stmt_match_field_order_mut = rb"""
data Span { start: u64; end: u64; }
machine clobber(s: @mutable Span) -> u64 { s.start = 100u64; s.end = 1u64; 0u64 }
machine bad(span: @mutable Span) -> u64 {
    match span.start <= span.end {
        true -> {
            let _: u64 = clobber(span);
            span.end - span.start
        },
        _ -> 0u64
    }
}
machine main() -> u8 { mutable s: Span; let _: u64 = bad(@mutable s); 0 }
"""

    neg_fwd_rec_clobber_same = rb"""
data Arena { arr: [u32; 4]; c: u64; }
machine bad(a: @mutable Arena) -> u64 requires a.c <= 16u64 terminates? {
    fill(a, 0u64);
    a.c + 1u64
    machine fill(a: @mutable Arena, i: u64) requires i <= 3u64 terminates? {
        transition i < 3u64 {
            true -> {
                a.arr[i] = 1u32;
                a.c = 18446744073709551615u64;
                fill(a, i + 1u64)
            },
            _ -> {}
        }
    }
}
machine main() -> u8 terminates? { mutable a: Arena; let _: u64 = match a.c <= 16u64 { true -> bad(@mutable a), _ -> 0u64 }; 0 }
"""

    return (
        [
            ("cast-sub-indexed-u32-and-recursive-fwd-helper",
             encode([("app", 0)], [], [(0, pos_src)], 0, b"main", paths=["main.omg"])[0], 42),
        ],
        [
            ("cast-sub-guard-inclusive-refused",
             encode([("app", 0)], [], [(0, neg_cast_sub_inclusive)], 0, b"main", paths=["main.omg"])[0], 2),
            ("cast-sub-guard-mutable-var-clobbered-refused",
             encode([("app", 0)], [], [(0, neg_cast_sub_mut_clobbered)], 0, b"main", paths=["main.omg"])[0], 2),
            ("cast-sub-guard-narrowing-cast-refused",
             encode([("app", 0)], [], [(0, neg_cast_sub_narrowing)], 0, b"main", paths=["main.omg"])[0], 2),
            ("indexed-u32-below-max-inclusive-refused",
             encode([("app", 0)], [], [(0, neg_indexed_u32_inclusive)], 0, b"main", paths=["main.omg"])[0], 2),
            ("indexed-u32-below-max-different-index-refused",
             encode([("app", 0)], [], [(0, neg_indexed_u32_diff_index)], 0, b"main", paths=["main.omg"])[0], 2),
            ("stmt-match-field-order-mutable-record-refused",
             encode([("app", 0)], [], [(0, neg_stmt_match_field_order_mut)], 0, b"main", paths=["main.omg"])[0], 2),
            ("forward-recursive-helper-clobbers-same-field-refused",
             encode([("app", 0)], [], [(0, neg_fwd_rec_clobber_same)], 0, b"main", paths=["main.omg"])[0], 2),
        ],
    )


def double_offset_soundness_copy_let_match_and_match_lower_cases():
    pos_src = rb"""
data Set {
    len: u64;
    spilled: bool;
    items: [u32; 16];
    buckets: [u32; 32];
}

data Out [copy] {
    ok: bool;
    pos: u64;
}

// 1. Forward sibling helper writing s.buckets inside spill(s) preserves s.len (offset 0)
//    without double-adding the narrowed offset past sizeof(Set).
machine spill(s: @mutable Set)
    terminates?
{
    zero(s, 0u64);
    s.spilled = true;

    machine zero(s: @mutable Set, i: u64)
        requires i <= 32u64
        terminates?
    {
        transition i < 32u64 {
            true -> {
                s.buckets[i] = 0u32;
                zero(s, i + 1u64)
            },
            _ -> {}
        }
    }
}

machine insert_item(s: @mutable Set, v: u32) -> bool
    terminates?
{
    match s.len >= 16u64 {
        true -> false,
        _ -> {
            match !s.spilled && s.len >= 4u64 {
                true -> spill(s),
                _ -> {}
            };
            let idx: u64 = s.len;
            s.items[idx] = v;
            s.len = idx + 1u64;
            true
        }
    }
}

// 2. Multi-word [copy] record returned from a block-armed let-match (JoinedMatchValue).
machine step(p: u64) -> Out
    requires p < 100u64
{
    Out { ok: true, pos: p + 10u64 }
}

machine run_out(flag: bool, s: @mutable Set, pos: u64) -> Out
    requires pos < 50u64
{
    let r: Out = match flag {
        true -> {
            s.buckets[0] = 7u32;
            step(pos)
        },
        _ -> {
            s.buckets[0] = 9u32;
            Out { ok: false, pos: pos }
        }
    };
    r
}

// 3. Transitive statement-arm interval + word ceiling and right-hand MatchExpr lower bound.
machine clamp_span(ds: u64, de: u64, new_end: u64) -> u64 {
    match ds <= de && de <= 256u64 {
        true -> {
            let safe_end: u64 = match new_end >= ds && new_end <= de {
                true -> new_end,
                _ -> ds
            };
            let e32: u32 = safe_end as u32;
            let rem: u64 = safe_end - ds;
            (e32 as u64) + rem
        },
        _ -> 0u64
    }
}

machine main() -> u8
    terminates?
{
    mutable s: Set;
    s.len = 4u64;
    let ok_ins: bool = insert_item(@mutable s, 77u32);
    let o1: Out = run_out(true, @mutable s, 32u64);
    let o2: Out = run_out(false, @mutable s, 11u64);
    let c1: u64 = clamp_span(10u64, 50u64, 26u64); // 26 + 16 = 42
    let c2: u64 = clamp_span(10u64, 50u64, 5u64);  // 10 + 0 = 10
    match ok_ins && s.spilled && s.len == 5u64 && s.items[4] == 77u32 &&
        o1.ok && o1.pos == 42u64 && !o2.ok && o2.pos == 11u64 && s.buckets[0] == 9u32 &&
        c1 == 42u64 && c2 == 10u64 {
        true -> 42u8,
        _ -> 1u8
    }
}
"""

    neg_double_offset = rb"""
data Ws { a: u64; b: u64; c: u64; }
machine top(ws: @mutable Ws) {
    helper(ws);
    machine helper(ws: @mutable Ws) {
        ws.b = 18446744073709551615u64;
    }
}
machine caller(ws: @mutable Ws) -> u64 requires ws.b <= 16u64 {
    top(ws);
    ws.b + 1u64
}
machine main() -> u8 {
    mutable ws: Ws;
    ws.b = 5u64;
    let _: u64 = match ws.b <= 16u64 { true -> caller(@mutable ws), _ -> 0u64 };
    0
}
"""

    neg_non_copy_let_match = rb"""
data State { a: u64; }
data NonCopy { ok: bool; pos: u64; }
machine bad(flag: bool, s: @mutable State) -> u64 {
    let r: NonCopy = match flag {
        true -> { s.a = 1u64; NonCopy { ok: true, pos: 1u64 } },
        _ -> { s.a = 2u64; NonCopy { ok: false, pos: 2u64 } }
    };
    r.pos
}
machine main() -> u8 { mutable s: State; let _: u64 = bad(true, @mutable s); 0 }
"""

    neg_wrong_arm_record_type = rb"""
data State { a: u64; }
data OutA [copy] { ok: bool; pos: u64; }
data OutB [copy] { ok: bool; pos: u64; }
machine bad(flag: bool, s: @mutable State) -> u64 {
    let r: OutA = match flag {
        true -> { s.a = 1u64; OutA { ok: true, pos: 1u64 } },
        _ -> { s.a = 2u64; OutB { ok: false, pos: 2u64 } }
    };
    r.pos
}
machine main() -> u8 { mutable s: State; let _: u64 = bad(true, @mutable s); 0 }
"""

    neg_match_lower_weak_fallback = rb"""
machine bad(ds: u64, de: u64, new_end: u64) -> u64 {
    match ds <= de && de <= 256u64 {
        true -> {
            let safe_end: u64 = match new_end >= ds && new_end <= de {
                true -> new_end,
                _ -> 0u64
            };
            safe_end - ds
        },
        _ -> 0u64
    }
}
machine main() -> u8 { let _: u64 = bad(10u64, 50u64, 5u64); 0 }
"""

    neg_match_lower_mut_left = rb"""
machine bad(init_ds: u64, de: u64, new_end: u64) -> u64 {
    mutable ds: u64 = init_ds;
    match ds <= de && de <= 256u64 {
        true -> {
            let safe_end: u64 = match new_end >= ds && new_end <= de {
                true -> new_end,
                _ -> ds
            };
            ds = 200u64;
            safe_end - ds
        },
        _ -> 0u64
    }
}
machine main() -> u8 { let _: u64 = bad(10u64, 50u64, 20u64); 0 }
"""

    neg_transitive_word_ceiling_too_wide = rb"""
machine bad(ds: u64, de: u64, new_end: u64) -> u32 {
    match ds <= de && de <= 4294967296u64 {
        true -> {
            let safe_end: u64 = match new_end >= ds && new_end <= de {
                true -> new_end,
                _ -> ds
            };
            safe_end as u32
        },
        _ -> 0u32
    }
}
machine main() -> u8 { let _: u32 = bad(10u64, 4294967296u64, 4294967296u64); 0 }
"""

    return (
        [
            ("double-offset-soundness-copy-let-match-and-match-lower",
             encode([("app", 0)], [], [(0, pos_src)], 0, b"main", paths=["main.omg"])[0], 42),
        ],
        [
            ("double-offset-forward-sibling-clobber-refused",
             encode([("app", 0)], [], [(0, neg_double_offset)], 0, b"main", paths=["main.omg"])[0], 2),
            ("copy-let-match-non-copy-record-refused",
             encode([("app", 0)], [], [(0, neg_non_copy_let_match)], 0, b"main", paths=["main.omg"])[0], 2),
            ("copy-let-match-wrong-arm-type-refused",
             encode([("app", 0)], [], [(0, neg_wrong_arm_record_type)], 0, b"main", paths=["main.omg"])[0], 1),
            ("match-lower-weak-fallback-refused",
             encode([("app", 0)], [], [(0, neg_match_lower_weak_fallback)], 0, b"main", paths=["main.omg"])[0], 2),
            ("match-lower-mutable-left-clobbered-refused",
             encode([("app", 0)], [], [(0, neg_match_lower_mut_left)], 0, b"main", paths=["main.omg"])[0], 2),
            ("transitive-stmt-arm-word-ceiling-too-wide-refused",
             encode([("app", 0)], [], [(0, neg_transitive_word_ceiling_too_wide)], 0, b"main", paths=["main.omg"])[0], 2),
        ],
    )


def inner_let_match_indexed_arm_and_mut_index_at_length_cases():
    pos_src = rb"""
data Pair [copy] { a: u64; b: u64; }
data Work { cur: [u32; 4]; vals: [u8; 256]; len: u64; }

machine pick_pair(flag: bool, x: u64) -> Pair
    terminates?
{
    let out: Pair = match flag {
        true -> {
            let t: u64 = x;
            Pair { a: t, b: 10u64 }
        },
        _ -> {
            let z: u64 = 20u64;
            Pair { a: z, b: x }
        }
    };
    out
}

machine step_cursor(ws: @mutable Work, d: u64) -> u8
    requires d < 4u64
    terminates?
{
    mutable out: u8 = 0u8;
    match ws.cur[d] < 256u32 {
        true -> {
            let v: u8 = ws.vals[ws.cur[d]];
            ws.cur[d] = ws.cur[d] + 1u32;
            out = v;
        },
        _ -> {}
    };
    out
}

machine copy_last(out: @[u8], i: u64, n: u64, acc: u8) -> u8
    requires i <= n, n <= out.length
    terminates?
{
    transition i < n {
        true -> copy_last(out, i + 1u64, n, out[i]),
        _ -> acc
    }
}

machine clamp_mut_len(ws: @mutable Work, out: @[u8]) -> u8
    terminates?
{
    let n: u64 = match ws.len <= 256u64 && ws.len <= out.length {
        true -> ws.len,
        _ -> match out.length <= 256u64 { true -> out.length, _ -> 256u64 }
    };
    copy_last(out, 0u64, n, 0u8)
}

machine main() -> u8
    terminates?
{
    let p: Pair = pick_pair(true, 32u64);
    let q: Pair = pick_pair(false, 7u64);
    mutable w: Work;
    w.cur[1] = 5u32;
    w.vals[5] = 19u8;
    w.len = 3u64;
    let v: u8 = step_cursor(@mutable w, 1u64);
    let buf: [u8; 4] = [10u8, 20u8, 23u8, 99u8];
    let c: u8 = clamp_mut_len(@mutable w, @buf[0..4]);
    match p.a == 32u64 && p.b == 10u64 && q.a == 20u64 && q.b == 7u64 &&
        v == 19u8 && w.cur[1] == 6u32 && c == 23u8 {
        true -> 42u8,
        _ -> 1u8
    }
}
"""

    neg_idx_clobber_dyn = rb"""
data Work { cur: [u32; 4]; }
machine step(ws: @mutable Work, d: u64, k: u64) -> u32
    requires d < 4u64, k < 4u64
{
    match ws.cur[d] < 256u32 {
        true -> {
            ws.cur[k] = 4294967295u32;
            ws.cur[d] = ws.cur[d] + 1u32;
        },
        _ -> {}
    };
    ws.cur[d]
}
machine main() -> u8 { mutable w: Work; let _: u32 = step(@mutable w, 0u64, 0u64); 0 }
"""

    neg_idx_clobber_lit = rb"""
data Work { cur: [u32; 4]; }
machine step(ws: @mutable Work, d: u64) -> u32
    requires d < 4u64
{
    match ws.cur[d] < 256u32 {
        true -> {
            ws.cur[0] = 4294967295u32;
            ws.cur[d] = ws.cur[d] + 1u32;
        },
        _ -> {}
    };
    ws.cur[d]
}
machine main() -> u8 { mutable w: Work; let _: u32 = step(@mutable w, 0u64); 0 }
"""

    neg_idx_clobber_call = rb"""
data Work { cur: [u32; 4]; }
machine clobber(ws: @mutable Work) {
    ws.cur[0] = 4294967295u32;
}
machine step(ws: @mutable Work, d: u64) -> u32
    requires d < 4u64
{
    match ws.cur[d] < 256u32 {
        true -> {
            clobber(ws);
            ws.cur[d] = ws.cur[d] + 1u32;
        },
        _ -> {}
    };
    ws.cur[d]
}
machine main() -> u8 { mutable w: Work; let _: u32 = step(@mutable w, 0u64); 0 }
"""

    neg_idx_mut_sel = rb"""
data Work { cur: [u32; 4]; }
machine step(ws: @mutable Work) -> u32 {
    mutable d: u64 = 0u64;
    match d < 4u64 && ws.cur[d] < 256u32 {
        true -> {
            d = 1u64;
            match d < 4u64 {
                true -> { ws.cur[d] = ws.cur[d] + 1u32; },
                _ -> {}
            };
        },
        _ -> {}
    };
    ws.cur[0]
}
machine main() -> u8 { mutable w: Work; w.cur[1] = 4294967295u32; let _: u32 = step(@mutable w); 0 }
"""

    neg_scoped_subtrahend = rb"""
machine bad(x: u32, lim: u32) -> u32
    requires lim >= 1u32
{
    mutable y: u32 = 0u32;
    mutable out: u32 = 0u32;
    match y <= lim && x <= lim - y {
        true -> {
            y = 1u32;
            match y >= 1u32 {
                true -> { out = x + 1u32; },
                _ -> {}
            };
        },
        _ -> {}
    };
    out
}
machine main() -> u8 { let _: u32 = bad(4294967295u32, 4294967295u32); 0 }
"""

    neg_mut_len_clobbered = rb"""
data Work { len: u64; }
machine bad_index(ws: @mutable Work, out: @[u8]) -> u8 {
    mutable r: u8 = 0u8;
    match ws.len < out.length {
        true -> {
            ws.len = 999u64;
            r = out[ws.len];
        },
        _ -> {}
    };
    r
}
machine main() -> u8 { mutable w: Work; let b: [u8; 4] = [1u8, 2u8, 3u8, 4u8]; let _: u8 = bad_index(@mutable w, @b[0..4]); 0 }
"""

    return (
        [
            ("inner-let-match-indexed-arm-and-mut-index-at-length",
             encode([("app", 0)], [], [(0, pos_src)], 0, b"main", paths=["main.omg"])[0], 42),
        ],
        [
            ("stmt-arm-indexed-clobbered-by-dynamic-write-refused",
             encode([("app", 0)], [], [(0, neg_idx_clobber_dyn)], 0, b"main", paths=["main.omg"])[0], 2),
            ("stmt-arm-indexed-clobbered-by-literal-write-refused",
             encode([("app", 0)], [], [(0, neg_idx_clobber_lit)], 0, b"main", paths=["main.omg"])[0], 2),
            ("stmt-arm-indexed-clobbered-by-call-refused",
             encode([("app", 0)], [], [(0, neg_idx_clobber_call)], 0, b"main", paths=["main.omg"])[0], 2),
            ("stmt-arm-indexed-mutable-selector-refused",
             encode([("app", 0)], [], [(0, neg_idx_mut_sel)], 0, b"main", paths=["main.omg"])[0], 2),
            ("scoped-subtrahend-place-across-inner-guard-refused",
             encode([("app", 0)], [], [(0, neg_scoped_subtrahend)], 0, b"main", paths=["main.omg"])[0], 2),
            ("mut-field-index-at-length-clobbered-refused",
             encode([("app", 0)], [], [(0, neg_mut_len_clobbered)], 0, b"main", paths=["main.omg"])[0], 2),
        ],
    )


def case_arm_rewind_transition_row_stmt_places_and_param_exit_cases():
    pos_src = rb"""
data Tag [copy] { case A; case B; }
data State { a: u64; b: u64; depth: u64; max_depth: u64; rem: u64; }

// Ensure transition_statements[0] has a non-borrow first argument to exercise
// retain_state_invocation initializing transition_row = -1 for ordinary calls.
machine earlier_non_borrow_transition(x: u64) -> u64
    terminates?
{
    loop(x)
    machine loop(k: u64) -> u64 terminates? {
        transition k > 0u64 {
            true -> loop(k - 1u64),
            _ -> k
        }
    }
}

machine write_b(s: @mutable State) -> u64
    terminates?
{
    s.b = 7u64;
    0u64
}

machine maybe_write_b(s: @mutable State, t: Tag) -> u64
    terminates?
{
    transition t {
        Tag::A -> {
            let _: u64 = write_b(s);
            0u64
        },
        Tag::B -> 0u64
    }
}

machine spill_like(s: @mutable State)
    terminates?
{
    touch_b(s);
    s.b = 9u64;
    machine touch_b(s: @mutable State) terminates? {
        s.b = 3u64;
    }
}

machine preserve_a_across_calls(s: @mutable State, t: Tag) -> u64
    requires s.a <= 10u64
    terminates?
{
    let _: u64 = maybe_write_b(s, t);
    spill_like(s);
    s.a + 1u64
}

machine leave_and_charge(s: @mutable State, amount: u64) -> u64
    terminates?
{
    match s.depth < s.max_depth {
        true -> {
            s.depth = s.depth + 1u64;
        },
        _ -> {}
    };
    match amount <= s.rem {
        true -> {
            s.rem = s.rem - amount;
            s.rem
        },
        _ -> 0u64
    }
}

machine compact_count(flags: @[bool], i: u64, w: u64, n: u64) -> u64
    requires w <= i && i <= n && n <= flags.length
    ensures result <= n
    terminates?
{
    transition i < n {
        true ->
            match flags[i] {
                true -> {
                    let next_w: u64 = w + 1u64;
                    compact_count(flags, i + 1u64, next_w, n)
                },
                _ -> compact_count(flags, i + 1u64, w, n)
            },
        _ -> w
    }
}

machine strict_below(n: u64) -> u64
    requires n >= 1u64
    ensures result < n
    terminates?
{
    0u64
}

machine main() -> u8
    terminates?
{
    let z: u64 = earlier_non_borrow_transition(3u64);
    mutable s: State;
    s.a = 9u64;
    s.depth = 2u64;
    s.max_depth = 5u64;
    s.rem = 30u64;
    let a1: u64 = match s.a <= 10u64 { true -> preserve_a_across_calls(@mutable s, Tag::A), _ -> 0u64 };
    let r1: u64 = leave_and_charge(@mutable s, 12u64);
    let fl: [bool; 4] = [true, false, true, true];
    let kept: u64 = compact_count(@fl[0..4], 0u64, 0u64, 4u64);
    let sb: u64 = strict_below(4u64);
    match z == 0u64 && a1 == 10u64 && s.b == 9u64 && s.depth == 3u64 && r1 == 18u64 && kept == 3u64 && sb == 0u64 {
        true -> 42u8,
        _ -> 1u8
    }
}
"""

    neg_case_arm_clobber = rb"""
data Tag [copy] { case A; case B; }
data Ws { a: u64; b: u64; }
machine clobber(ws: @mutable Ws) -> u64 {
    ws.a = 18446744073709551615u64;
    0u64
}
machine maybe_clobber(ws: @mutable Ws, t: Tag) -> u64 {
    transition t {
        Tag::A -> {
            let _: u64 = clobber(ws);
            0u64
        },
        Tag::B -> 0u64
    }
}
machine bad(ws: @mutable Ws, t: Tag) -> u64 requires ws.a <= 10u64 {
    let _: u64 = maybe_clobber(ws, t);
    ws.a + 1u64
}
machine main() -> u8 {
    mutable w: Ws;
    w.a = 5u64;
    let _: u64 = match w.a <= 10u64 { true -> bad(@mutable w, Tag::A), _ -> 0u64 };
    0
}
"""

    neg_stmt_u64_write_clobber = rb"""
data S { depth: u64; max_depth: u64; }
machine bad(s: @mutable S) {
    match s.depth < s.max_depth {
        true -> {
            s.depth = 18446744073709551615u64;
            s.depth = s.depth + 1u64;
        },
        _ -> {}
    };
}
machine main() -> u8 { mutable s: S; bad(@mutable s); 0 }
"""

    neg_stmt_u64_call_clobber = rb"""
data S { depth: u64; max_depth: u64; }
machine clobber(s: @mutable S) { s.depth = 18446744073709551615u64; }
machine bad(s: @mutable S) {
    match s.depth < s.max_depth {
        true -> {
            clobber(s);
            s.depth = s.depth + 1u64;
        },
        _ -> {}
    };
}
machine main() -> u8 { mutable s: S; bad(@mutable s); 0 }
"""

    neg_stmt_place_order_clobber = rb"""
data S { rem: u64; }
machine bad(s: @mutable S, amount: u64) -> u64 {
    match amount <= s.rem {
        true -> {
            s.rem = 0u64;
            s.rem = s.rem - amount;
            s.rem
        },
        _ -> 0u64
    }
}
machine main() -> u8 { mutable s: S; let _: u64 = bad(@mutable s, 5u64); 0 }
"""

    neg_param_upper_bad_rec = rb"""
machine helper(k: u64) -> u64
    ensures result <= k
{
    k
}
machine bad(n: u64, m: u64) -> u64
    requires n <= m
    ensures result <= n
{
    helper(m)
}
machine main() -> u8 { let _: u64 = bad(1u64, 5u64); 0 }
"""

    neg_param_upper_strict_mismatch = rb"""
machine bad(w: u64, n: u64) -> u64
    requires w <= n
    ensures result < n
{
    w
}
machine main() -> u8 { let _: u64 = bad(5u64, 5u64); 0 }
"""

    neg_param_upper_unproven_return = rb"""
machine bad(n: u64) -> u64
    requires n < 100u64
    ensures result <= n
{
    let next: u64 = n + 1u64;
    next
}
machine main() -> u8 { let _: u64 = bad(5u64); 0 }
"""

    return (
        [
            ("case-arm-rewind-transition-row-stmt-places-and-param-exit",
             encode([("app", 0)], [], [(0, pos_src)], 0, b"main", paths=["main.omg"])[0], 42),
        ],
        [
            ("case-transition-arm-call-clobber-refused",
             encode([("app", 0)], [], [(0, neg_case_arm_clobber)], 0, b"main", paths=["main.omg"])[0], 2),
            ("stmt-arm-mut-place-u64-below-max-write-clobber-refused",
             encode([("app", 0)], [], [(0, neg_stmt_u64_write_clobber)], 0, b"main", paths=["main.omg"])[0], 2),
            ("stmt-arm-mut-place-u64-below-max-call-clobber-refused",
             encode([("app", 0)], [], [(0, neg_stmt_u64_call_clobber)], 0, b"main", paths=["main.omg"])[0], 2),
            ("stmt-arm-mut-place-order-clobbered-refused",
             encode([("app", 0)], [], [(0, neg_stmt_place_order_clobber)], 0, b"main", paths=["main.omg"])[0], 2),
            ("result-param-upper-callee-arg-too-large-refused",
             encode([("app", 0)], [], [(0, neg_param_upper_bad_rec)], 0, b"main", paths=["main.omg"])[0], 2),
            ("result-param-upper-strict-mismatch-refused",
             encode([("app", 0)], [], [(0, neg_param_upper_strict_mismatch)], 0, b"main", paths=["main.omg"])[0], 2),
            ("result-param-upper-unproven-successor-refused",
             encode([("app", 0)], [], [(0, neg_param_upper_unproven_return)], 0, b"main", paths=["main.omg"])[0], 2),
        ],
    )


def slice_read_bitand_midpoint_joined_match_and_transitive_length_cases():
    pos_src = rb"""
machine check_le(a: u64, b: u64) -> u64 requires a <= b { b - a }

machine slice_refl(s: @[u64], i: u64) -> u64 requires i < s.length {
    check_le(s[i], s[i])
}

machine bitand_probe(words: @[u64], pos: u64, mask: u64) -> u64
    requires mask < words.length
{
    let cur: u64 = pos & mask;
    let next: u64 = (cur + 1u64) & mask;
    let a: u64 = words[cur];
    let b: u64 = words[next];
    a ^ b ^ b
}

machine bsearch_step(arr: @[u64], lo: u64, hi: u64) -> u64
    requires hi <= arr.length
{
    match lo < hi {
        false -> lo,
        true -> {
            let mid: u64 = lo + (hi - lo) / 2u64;
            let v: u64 = arr[mid];
            match v == 3u64 { true -> mid + 1u64, _ -> 0u64 }
        }
    }
}

machine joined_diff(flag: bool, a: u64, b: u64) -> u64 {
    let m: u64 = match flag {
        true -> 0u64,
        false -> {
            let cap: u64 = a;
            match cap < b { true -> cap, false -> b }
        }
    };
    b - m
}

machine need_le(s: @[u64], n: u64) -> u64 requires n <= s.length { n }

machine transitive_compound(s: @[u64], a: u64, b: u64) -> u64 {
    match (a <= b) && (b <= s.length) {
        true -> need_le(s, a),
        false -> 0u64
    }
}

machine transitive_nested(s: @[u64], a: u64, b: u64) -> u64 {
    match b <= s.length {
        false -> 0u64,
        true -> match a <= b {
            true -> need_le(s, a),
            false -> 0u64
        }
    }
}

machine main() -> u8 {
    let arr: [u64; 4] = [1u64, 2u64, 3u64, 4u64];
    let w: [u64; 4] = [10u64, 42u64, 30u64, 40u64];
    let r1: u64 = slice_refl(@arr[..], 2u64);
    let r2: u64 = bitand_probe(@w[..], 5u64, 3u64);
    let r3: u64 = bsearch_step(@arr[..], 0u64, 4u64);
    let r4: u64 = joined_diff(false, 10u64, 52u64);
    let r5: u64 = transitive_compound(@arr[..], 3u64, 4u64);
    let r6: u64 = transitive_nested(@arr[..], 3u64, 4u64);
    match (r1 == 0u64) && (r2 == 42u64) && (r3 == 3u64) && (r4 == 42u64) && (r5 == 3u64) && (r6 == 3u64) {
        true -> 42,
        _ -> 1
    }
}
"""

    neg_slice_mut = rb"""
machine check(a: u64, b: u64) -> u64 requires a <= b { b - a }
machine bump(s: @mutable [u64]) -> u64 requires s.length > 0u64 { s[0u64] = 1u64; s[0u64] }
machine run(s: @mutable [u64]) -> u64 requires s.length > 0u64 {
    let a: u64 = s[0u64];
    _ = bump(s);
    check(a, s[0u64])
}
machine main() -> u8 {
    mutable arr: [u64; 1] = [9u64];
    _ = run(@mutable arr[..]);
    0
}
"""

    neg_slice_mut_idx = rb"""
machine check(a: u64, b: u64) -> u64 requires a <= b { b - a }
machine run(s: @[u64]) -> u64 requires s.length >= 2u64 {
    mutable i: u64 = 1u64;
    let first: u64 = match i < 2u64 { true -> s[i], _ -> 0u64 };
    i = 0u64;
    match i < 2u64 { true -> check(first, s[i]), _ -> 0u64 }
}
machine main() -> u8 {
    let arr: [u64; 2] = [5u64, 10u64];
    _ = run(@arr[..]);
    0
}
"""

    neg_bitand_non_strict = rb"""
machine probe(words: @[u64], pos: u64, mask: u64) -> u64
    requires mask <= words.length
{
    let cur: u64 = pos & mask;
    words[cur]
}
machine main() -> u8 {
    let w: [u64; 4] = [1u64, 2u64, 3u64, 4u64];
    _ = probe(@w[..], 4u64, 4u64);
    0
}
"""

    neg_bitand_mut_mask = rb"""
machine probe(words: @[u64], pos: u64) -> u64
    requires words.length >= 4u64
{
    mutable mask: u64 = 100u64;
    let cur: u64 = pos & mask;
    mask = 1u64;
    match mask < words.length {
        true -> words[cur],
        _ -> 0u64
    }
}
machine main() -> u8 {
    let w: [u64; 4] = [1u64, 2u64, 3u64, 4u64];
    _ = probe(@w[..], 99u64);
    0
}
"""

    neg_bitand_succ_unbounded = rb"""
machine probe(pos: u64, mask: u64) -> u64 {
    let cur: u64 = pos & mask;
    cur + 1u64
}
machine main() -> u8 { _ = probe(1u64, 1u64); 0 }
"""

    neg_midpoint_index_non_strict = rb"""
machine bsearch(arr: @[u64], lo: u64, hi: u64) -> u64
    requires hi <= arr.length
{
    match lo <= hi {
        false -> lo,
        true -> {
            let mid: u64 = lo + (hi - lo) / 2u64;
            arr[mid]
        }
    }
}
machine main() -> u8 {
    let a: [u64; 4] = [1u64, 2u64, 3u64, 4u64];
    _ = bsearch(@a[..], 4u64, 4u64);
    0
}
"""

    neg_midpoint_succ_non_strict = rb"""
machine bsearch(lo: u64, hi: u64) -> u64 {
    match lo <= hi {
        false -> lo,
        true -> {
            let mid: u64 = lo + (hi - lo) / 2u64;
            mid + 1u64
        }
    }
}
machine main() -> u8 { _ = bsearch(0u64, 1u64); 0 }
"""

    neg_joined_bad_arm = rb"""
machine diff(flag: bool, a: u64, b: u64, c: u64) -> u64 {
    let m: u64 = match flag {
        true -> { let t: u64 = c; t },
        false -> { match a < b { true -> a, false -> b } }
    };
    b - m
}
machine main() -> u8 { _ = diff(true, 1u64, 5u64, 99u64); 0 }
"""

    neg_joined_mut_right = rb"""
machine diff(a: u64, b0: u64) -> u64 {
    mutable b: u64 = b0;
    let m: u64 = match a <= b { true -> { let t: u64 = a; t }, false -> { let t: u64 = b; t } };
    b = 0u64;
    b - m
}
machine main() -> u8 { _ = diff(10u64, 20u64); 0 }
"""

    neg_match_expr_mut_right = rb"""
machine diff(a: u64, b0: u64) -> u64 {
    mutable b: u64 = b0;
    let m: u64 = match a <= b { true -> a, false -> b };
    b = 0u64;
    b - m
}
machine main() -> u8 { _ = diff(10u64, 20u64); 0 }
"""

    neg_transitive_cycle = rb"""
machine need(s: @[u64], n: u64) -> u64 requires n <= s.length { n }
machine run(s: @[u64], a: u64, b: u64) -> u64 {
    match b <= a {
        false -> 0u64,
        true -> match a <= b {
            true -> need(s, a),
            false -> 0u64
        }
    }
}
machine main() -> u8 {
    let arr: [u64; 4] = [1u64, 2u64, 3u64, 4u64];
    _ = run(@arr[..], 3u64, 4u64);
    0
}
"""

    neg_transitive_strict_needed = rb"""
machine need(s: @[u64], n: u64) -> u64 requires n < s.length { s[n] }
machine run(s: @[u64], a: u64, b: u64) -> u64 {
    match b <= s.length {
        false -> 0u64,
        true -> match a <= b {
            true -> need(s, a),
            false -> 0u64
        }
    }
}
machine main() -> u8 {
    let arr: [u64; 4] = [1u64, 2u64, 3u64, 4u64];
    _ = run(@arr[..], 4u64, 4u64);
    0
}
"""

    return (
        [
            ("slice-read-bitand-midpoint-joined-match-and-transitive-length",
             encode([("app", 0)], [], [(0, pos_src)], 0, b"main", paths=["main.omg"])[0], 42),
        ],
        [
            ("slice-read-reflexive-mut-slice-refused",
             encode([("app", 0)], [], [(0, neg_slice_mut)], 0, b"main", paths=["main.omg"])[0], 2),
            ("slice-read-reflexive-mut-index-refused",
             encode([("app", 0)], [], [(0, neg_slice_mut_idx)], 0, b"main", paths=["main.omg"])[0], 2),
            ("bitand-index-non-strict-mask-refused",
             encode([("app", 0)], [], [(0, neg_bitand_non_strict)], 0, b"main", paths=["main.omg"])[0], 2),
            ("bitand-index-mut-mask-refused",
             encode([("app", 0)], [], [(0, neg_bitand_mut_mask)], 0, b"main", paths=["main.omg"])[0], 2),
            ("bitand-succ-unbounded-refused",
             encode([("app", 0)], [], [(0, neg_bitand_succ_unbounded)], 0, b"main", paths=["main.omg"])[0], 2),
            ("midpoint-index-non-strict-lo-le-hi-refused",
             encode([("app", 0)], [], [(0, neg_midpoint_index_non_strict)], 0, b"main", paths=["main.omg"])[0], 2),
            ("midpoint-succ-non-strict-lo-le-hi-refused",
             encode([("app", 0)], [], [(0, neg_midpoint_succ_non_strict)], 0, b"main", paths=["main.omg"])[0], 2),
            ("joined-match-scalar-upper-bad-arm-refused",
             encode([("app", 0)], [], [(0, neg_joined_bad_arm)], 0, b"main", paths=["main.omg"])[0], 2),
            ("joined-match-scalar-upper-mut-right-refused",
             encode([("app", 0)], [], [(0, neg_joined_mut_right)], 0, b"main", paths=["main.omg"])[0], 2),
            ("match-expr-scalar-upper-mut-right-refused",
             encode([("app", 0)], [], [(0, neg_match_expr_mut_right)], 0, b"main", paths=["main.omg"])[0], 2),
            ("transitive-index-at-length-nested-cycle-refused",
             encode([("app", 0)], [], [(0, neg_transitive_cycle)], 0, b"main", paths=["main.omg"])[0], 2),
            ("transitive-index-at-length-nested-strict-needed-refused",
             encode([("app", 0)], [], [(0, neg_transitive_strict_needed)], 0, b"main", paths=["main.omg"])[0], 2),
        ],
    )


def word_ceiling_lit_add_ne_max_derived_lower_and_diff_order_cases():
    pos_src = rb"""
machine narrow_succ(count: u64, idx: u64) -> u32
    requires count <= 4294967295u64
{
    match idx < count {
        true -> (idx + 1u64) as u32,
        false -> 0u32
    }
}

machine inc_u32_ne_max(x: u32) -> u32 {
    match x == 4294967295u32 {
        true -> 0u32,
        false -> x + 1u32
    }
}

machine inc_u64_ne_max(x: u64) -> u64 {
    match x != 0xFFFF_FFFF_FFFF_FFFFu64 {
        true -> x + 1u64,
        false -> 0u64
    }
}

machine clamped_span(base: u64, rs: u64, re: u64) -> u64 {
    let lo: u64 = match rs > base { true -> rs, false -> base };
    match lo < re {
        true -> re - base,
        false -> 0u64
    }
}

machine copy_diff(dst: @[u64], split: u64, total: u64, idx: u64) -> u64
    requires split <= total
    requires (total - split) <= dst.length
    terminates?
{
    match idx < total - split {
        false -> idx,
        true -> copy_diff(dst, split, total, idx + 1u64)
    }
}

machine run_diff(dst: @[u64], split: u64, total: u64) -> u64 terminates? {
    match split <= total {
        false -> 0u64,
        true -> {
            let taken: u64 = total - split;
            match taken <= dst.length {
                true -> copy_diff(dst, split, total, 0u64),
                false -> 0u64
            }
        }
    }
}

machine main() -> u8 terminates? {
    let buf: [u64; 4] = [0u64, 0u64, 0u64, 0u64];
    let a: u32 = narrow_succ(100u64, 41u64);
    let b: u32 = inc_u32_ne_max(41u32);
    let c: u64 = inc_u64_ne_max(41u64);
    let d: u64 = clamped_span(10u64, 20u64, 52u64);
    let e: u64 = run_diff(@buf[..], 10u64, 13u64);
    match (a == 42u32) && (b == 42u32) && (c == 42u64) && (d == 42u64) && (e == 3u64) {
        true -> 42,
        _ -> 1
    }
}
"""

    neg_word_ceil_off_by_one = rb"""
machine f(count: u64, idx: u64) -> u32
    requires count <= 4294967296u64
{
    match idx < count {
        true -> (idx + 1u64) as u32,
        false -> 0u32
    }
}
machine main() -> u8 { _ = f(100u64, 41u64); 0 }
"""

    neg_word_ceil_non_strict = rb"""
machine f(count: u64, idx: u64) -> u32
    requires count <= 4294967295u64
{
    match idx <= count {
        true -> (idx + 1u64) as u32,
        false -> 0u32
    }
}
machine main() -> u8 { _ = f(100u64, 41u64); 0 }
"""

    neg_ne_u32_non_max = rb"""
machine inc(x: u32) -> u32 {
    match x == 4294967294u32 {
        true -> 0u32,
        false -> x + 1u32
    }
}
machine main() -> u8 { _ = inc(41u32); 0 }
"""

    neg_ne_u64_plus_two = rb"""
machine inc2(x: u64) -> u64 {
    match x != 0xFFFF_FFFF_FFFF_FFFFu64 {
        true -> x + 2u64,
        false -> 0u64
    }
}
machine main() -> u8 { _ = inc2(41u64); 0 }
"""

    neg_derived_lower_mut_lo = rb"""
machine span(base: u64, rs: u64, re: u64) -> u64 {
    mutable lo: u64 = match rs > base { true -> rs, false -> base };
    lo = 0u64;
    match lo < re {
        true -> re - base,
        false -> 0u64
    }
}
machine main() -> u8 { _ = span(10u64, 20u64, 5u64); 0 }
"""

    neg_derived_lower_strict_from_incl = rb"""
machine need_lt(a: u64, b: u64) -> u64 requires a < b { b - a }
machine span(base: u64, rs: u64, re: u64) -> u64 {
    let lo: u64 = match rs > base { true -> rs, false -> base };
    match lo <= re {
        true -> need_lt(base, re),
        false -> 0u64
    }
}
machine main() -> u8 { _ = span(10u64, 5u64, 10u64); 0 }
"""

    neg_diff_unguarded = rb"""
machine need_diff(dst: @[u64], split: u64, total: u64) -> u64
    requires split <= total
    requires (total - split) <= dst.length
{
    total - split
}
machine run(dst: @[u64], split: u64, total: u64) -> u64 {
    match split <= total {
        true -> need_diff(dst, split, total),
        false -> 0u64
    }
}
machine main() -> u8 {
    let buf: [u64; 2] = [0u64, 0u64];
    _ = run(@buf[..], 0u64, 10u64);
    0
}
"""

    neg_diff_mut_split = rb"""
machine need_diff(dst: @[u64], split: u64, total: u64) -> u64
    requires split <= total
    requires (total - split) <= dst.length
{
    total - split
}
machine run(dst: @[u64], split0: u64, total: u64) -> u64 {
    mutable split: u64 = split0;
    match split <= total {
        false -> 0u64,
        true -> {
            let taken: u64 = total - split;
            split = 0u64;
            match taken <= dst.length {
                true -> need_diff(dst, split, total),
                false -> 0u64
            }
        }
    }
}
machine main() -> u8 {
    let buf: [u64; 2] = [0u64, 0u64];
    _ = run(@buf[..], 9u64, 10u64);
    0
}
"""

    neg_diff_strict_mismatch = rb"""
machine need_diff(dst: @[u64], split: u64, total: u64) -> u64
    requires split <= total
    requires (total - split) < dst.length
{
    total - split
}
machine run(dst: @[u64], split: u64, total: u64) -> u64 {
    match split <= total {
        false -> 0u64,
        true -> {
            let taken: u64 = total - split;
            match taken <= dst.length {
                true -> need_diff(dst, split, total),
                false -> 0u64
            }
        }
    }
}
machine main() -> u8 {
    let buf: [u64; 2] = [0u64, 0u64];
    _ = run(@buf[..], 0u64, 2u64);
    0
}
"""

    return (
        [
            ("word-ceiling-lit-add-ne-max-derived-lower-and-diff-order",
             encode([("app", 0)], [], [(0, pos_src)], 0, b"main", paths=["main.omg"])[0], 42),
        ],
        [
            ("word-ceil-lit-add-off-by-one-refused",
             encode([("app", 0)], [], [(0, neg_word_ceil_off_by_one)], 0, b"main", paths=["main.omg"])[0], 2),
            ("word-ceil-lit-add-non-strict-refused",
             encode([("app", 0)], [], [(0, neg_word_ceil_non_strict)], 0, b"main", paths=["main.omg"])[0], 2),
            ("ne-u32-non-max-succ-refused",
             encode([("app", 0)], [], [(0, neg_ne_u32_non_max)], 0, b"main", paths=["main.omg"])[0], 2),
            ("ne-u64-max-plus-two-refused",
             encode([("app", 0)], [], [(0, neg_ne_u64_plus_two)], 0, b"main", paths=["main.omg"])[0], 2),
            ("derived-lower-guard-mut-lo-refused",
             encode([("app", 0)], [], [(0, neg_derived_lower_mut_lo)], 0, b"main", paths=["main.omg"])[0], 2),
            ("derived-lower-guard-strict-from-incl-refused",
             encode([("app", 0)], [], [(0, neg_derived_lower_strict_from_incl)], 0, b"main", paths=["main.omg"])[0], 2),
            ("diff-order-entry-unguarded-refused",
             encode([("app", 0)], [], [(0, neg_diff_unguarded)], 0, b"main", paths=["main.omg"])[0], 2),
            ("diff-order-entry-mut-split-refused",
             encode([("app", 0)], [], [(0, neg_diff_mut_split)], 0, b"main", paths=["main.omg"])[0], 2),
            ("diff-order-entry-strict-mismatch-refused",
             encode([("app", 0)], [], [(0, neg_diff_strict_mismatch)], 0, b"main", paths=["main.omg"])[0], 2),
        ],
    )


def transitive_floor_diff_index_lower_order_sum_diff_and_shift_snapshot_cases():
    pos_src = rb"""
machine step_floor(a: u64, b: u64) -> u64 requires a >= 1u64 {
    match b > a { true -> b - 2u64, false -> 0u64 }
}

machine pick_diff_a(s: @[u8], cur: u64, k: u64) -> u8 requires cur < s.length {
    match k <= cur { true -> s[cur - k], false -> 0u8 }
}

machine pick_diff_b(s: @[u8], cur: u64) -> u8 requires cur <= s.length {
    match cur > 0u64 { true -> s[cur - 1u64], false -> 0u8 }
}

machine lower_p1(s: @[u8], pos: u64, cur: u64) -> u8 {
    match pos > cur {
        true -> 0u8,
        false -> match cur < s.length { true -> s[pos], false -> 0u8 }
    }
}

machine lower_p2(s: @[u8], pos: u64, cur: u64) -> u8 {
    match cur < s.length {
        false -> 0u8,
        true -> match pos <= cur { true -> s[pos], false -> 0u8 }
    }
}

machine lower_p3(s: @[u8], pos: u64, cur: u64) -> u8 requires pos <= cur {
    match cur < s.length { true -> s[pos], false -> 0u8 }
}

machine lower_p4(s: @[u8], pos: u64, cur: u64) -> u8 requires pos < cur {
    match cur <= s.length { true -> s[pos], false -> 0u8 }
}

machine sum_diff_p1(s: @[u8], split: u64, total: u64, idx: u64) -> u8
    requires total <= s.length
    requires split <= total
{
    match idx < total - split { true -> s[split + idx], false -> 0u8 }
}

machine sum_diff_p2(s: @[u8], split: u64, total: u64, idx: u64) -> u8
    requires total < s.length
    requires split <= total
{
    match idx <= total - split { true -> s[split + idx], false -> 0u8 }
}

machine main() -> u8 terminates? {
    mutable arr: [u8; 4];
    arr[0] = 10u8;
    arr[1] = 20u8;
    arr[2] = 22u8;
    arr[3] = 30u8;
    let ok_floor: bool = step_floor(2u64, 44u64) == 42u64;
    let ok_diff: bool = (pick_diff_a(@arr[0..4], 2u64, 1u64) == 20u8) &&
        (pick_diff_b(@arr[0..4], 3u64) == 22u8);
    let ok_lower: bool = (lower_p1(@arr[0..4], 1u64, 2u64) == 20u8) &&
        (lower_p2(@arr[0..4], 1u64, 2u64) == 20u8) &&
        (lower_p3(@arr[0..4], 1u64, 2u64) == 20u8) &&
        (lower_p4(@arr[0..4], 2u64, 4u64) == 22u8);
    let ok_sum_diff: bool = (sum_diff_p1(@arr[0..4], 1u64, 4u64, 1u64) == 22u8) &&
        (sum_diff_p2(@arr[0..4], 1u64, 3u64, 2u64) == 30u8);
    match ok_floor && ok_diff && ok_lower && ok_sum_diff {
        true -> 42u8,
        false -> 1u8
    }
}
"""
    neg_shifted_sub_snapshot = rb"""
machine need_le(x: u64, y: u64) -> u8 requires x <= y { 0u8 }
machine main() -> u8 {
    mutable a: u64;
    a = 10u64;
    match a >= 1u64 {
        false -> 1u8,
        true -> {
            let d: u64 = a - 1u64;
            a = 0u64;
            let b: u64 = 5u64;
            match a <= b {
                true -> need_le(d, b),
                false -> 1u8
            }
        }
    }
}
"""
    neg_order_base_add_snapshot = rb"""
machine need_le(x: u64, y: u64) -> u8 requires x <= y { 0u8 }
machine main() -> u8 {
    mutable a: u64;
    a = 10u64;
    match a < 100u64 {
        false -> 1u8,
        true -> {
            let s: u64 = a + 1u64;
            a = 0u64;
            let b: u64 = 5u64;
            match a < b {
                true -> need_le(s, b),
                false -> 1u8
            }
        }
    }
}
"""
    neg_floor_nonstrict = rb"""
machine step(a: u64, b: u64) -> u64 requires a >= 1u64 {
    match b >= a { true -> b - 2u64, false -> 0u64 }
}
machine main() -> u8 { let _x: u64 = step(1u64, 1u64); 0u8 }
"""
    neg_floor_mut = rb"""
machine main() -> u8 {
    mutable a: u64;
    a = 2u64;
    let b: u64 = 1u64;
    match a >= 1u64 {
        true -> {
            a = 0u64;
            match b > a {
                true -> { let _z: u64 = b - 2u64; 0u8 },
                false -> 1u8
            }
        },
        false -> 2u8
    }
}
"""
    neg_diff_index_weak = rb"""
machine pick(s: @[u8], cur: u64, k: u64) -> u8 requires cur <= s.length {
    match k <= cur { true -> s[cur - k], false -> 0u8 }
}
machine main() -> u8 { mutable arr: [u8; 2]; pick(@arr[0..2], 2u64, 0u64) }
"""
    neg_diff_index_mut = rb"""
machine pick(s: @[u8]) -> u8 {
    mutable cur: u64;
    cur = 5u64;
    match cur >= 1u64 {
        false -> 0u8,
        true -> {
            let d: u64 = cur - 1u64;
            cur = 0u64;
            match cur < s.length { true -> s[d], false -> 0u8 }
        }
    }
}
machine main() -> u8 { mutable arr: [u8; 2]; pick(@arr[0..2]) }
"""
    neg_lower_both_weak = rb"""
machine bad(s: @[u8], pos: u64, cur: u64) -> u8 {
    match pos <= cur {
        false -> 0u8,
        true -> match cur <= s.length { true -> s[pos], false -> 0u8 }
    }
}
machine main() -> u8 { mutable arr: [u8; 2]; bad(@arr[0..2], 2u64, 2u64) }
"""
    neg_lower_mut_pos = rb"""
machine bad(s: @[u8], cur: u64) -> u8 {
    mutable pos: u64;
    pos = 0u64;
    match pos <= cur {
        false -> 0u8,
        true -> {
            pos = 99u64;
            match cur < s.length { true -> s[pos], false -> 0u8 }
        }
    }
}
machine main() -> u8 { mutable arr: [u8; 2]; bad(@arr[0..2], 1u64) }
"""
    neg_lower_mut_cur = rb"""
machine bad(s: @[u8], pos: u64) -> u8 {
    mutable cur: u64;
    cur = 99u64;
    match pos <= cur {
        false -> 0u8,
        true -> {
            cur = 0u64;
            match cur < s.length { true -> s[pos], false -> 0u8 }
        }
    }
}
machine main() -> u8 { mutable arr: [u8; 2]; bad(@arr[0..2], 5u64) }
"""
    neg_sum_diff_both_weak = rb"""
machine bad(s: @[u8], split: u64, total: u64, idx: u64) -> u8
    requires total <= s.length
    requires split <= total
{
    match idx <= total - split { true -> s[split + idx], false -> 0u8 }
}
machine main() -> u8 { mutable arr: [u8; 4]; bad(@arr[0..4], 1u64, 4u64, 3u64) }
"""
    neg_sum_diff_missing_upper = rb"""
machine bad(s: @[u8], split: u64, total: u64, idx: u64) -> u8
    requires split <= total
{
    match idx < total - split { true -> s[split + idx], false -> 0u8 }
}
machine main() -> u8 { mutable arr: [u8; 2]; bad(@arr[0..2], 1u64, 10u64, 5u64) }
"""
    neg_sum_diff_mut_sum = rb"""
machine bad(s: @[u8], total: u64, idx: u64) -> u8
    requires total <= s.length
    requires idx < 100u64
{
    mutable split: u64;
    split = 10u64;
    match split < 100u64 {
        false -> 0u8,
        true -> {
            let sum: u64 = split + idx;
            split = 0u64;
            match split <= total {
                false -> 0u8,
                true -> match idx < total - split { true -> s[sum], false -> 0u8 }
            }
        }
    }
}
machine main() -> u8 { mutable arr: [u8; 4]; bad(@arr[0..4], 4u64, 1u64) }
"""
    neg_sum_diff_mut_diff = rb"""
machine bad(s: @[u8], split: u64, idx: u64) -> u8 {
    mutable total: u64;
    total = 10u64;
    match split <= total {
        false -> 0u8,
        true -> {
            let d: u64 = total - split;
            total = 0u64;
            match total <= s.length {
                false -> 0u8,
                true -> match idx < d { true -> s[split + idx], false -> 0u8 }
            }
        }
    }
}
machine main() -> u8 { mutable arr: [u8; 2]; bad(@arr[0..2], 1u64, 5u64) }
"""
    return (
        [
            ("transitive-floor-diff-index-lower-order-and-sum-diff",
             encode([("app", 0)], [], [(0, pos_src)], 0, b"main", paths=["main.omg"])[0], 42),
        ],
        [
            ("shifted-order-sub-mut-minuend-snapshot-refused",
             encode([("app", 0)], [], [(0, neg_shifted_sub_snapshot)], 0, b"main", paths=["main.omg"])[0], 2),
            ("order-base-add-mut-addend-snapshot-refused",
             encode([("app", 0)], [], [(0, neg_order_base_add_snapshot)], 0, b"main", paths=["main.omg"])[0], 2),
            ("transitive-guard-floor-nonstrict-refused",
             encode([("app", 0)], [], [(0, neg_floor_nonstrict)], 0, b"main", paths=["main.omg"])[0], 2),
            ("transitive-guard-floor-mut-subject-refused",
             encode([("app", 0)], [], [(0, neg_floor_mut)], 0, b"main", paths=["main.omg"])[0], 2),
            ("diff-index-at-length-weak-minuend-refused",
             encode([("app", 0)], [], [(0, neg_diff_index_weak)], 0, b"main", paths=["main.omg"])[0], 2),
            ("diff-index-at-length-mut-snapshot-refused",
             encode([("app", 0)], [], [(0, neg_diff_index_mut)], 0, b"main", paths=["main.omg"])[0], 2),
            ("lower-order-slice-both-weak-refused",
             encode([("app", 0)], [], [(0, neg_lower_both_weak)], 0, b"main", paths=["main.omg"])[0], 2),
            ("lower-order-slice-mut-index-refused",
             encode([("app", 0)], [], [(0, neg_lower_mut_pos)], 0, b"main", paths=["main.omg"])[0], 2),
            ("lower-order-slice-mut-mid-refused",
             encode([("app", 0)], [], [(0, neg_lower_mut_cur)], 0, b"main", paths=["main.omg"])[0], 2),
            ("sum-at-bounded-diff-both-weak-refused",
             encode([("app", 0)], [], [(0, neg_sum_diff_both_weak)], 0, b"main", paths=["main.omg"])[0], 2),
            ("sum-at-bounded-diff-missing-upper-refused",
             encode([("app", 0)], [], [(0, neg_sum_diff_missing_upper)], 0, b"main", paths=["main.omg"])[0], 2),
            ("sum-at-bounded-diff-mut-sum-refused",
             encode([("app", 0)], [], [(0, neg_sum_diff_mut_sum)], 0, b"main", paths=["main.omg"])[0], 2),
            ("sum-at-bounded-diff-mut-diff-refused",
             encode([("app", 0)], [], [(0, neg_sum_diff_mut_diff)], 0, b"main", paths=["main.omg"])[0], 2),
        ],
    )


def nested_value_match_i8_i16_and_successor_slice_cases():
    pos_nested = rb"""
data Pair [copy] { tag: u8; val: u64; }
machine make_val(x: u64) -> u64 { x }
machine f1(a: bool, b: u8, x: u64) -> Pair {
    let out: Pair = match a {
        false -> Pair { tag: 0u8, val: 0u64 },
        true ->
            match b == 0u8 {
                true -> Pair { tag: 1u8, val: 10u64 },
                false ->
                    match b == 1u8 {
                        true -> {
                            let v: u64 = make_val(x);
                            Pair { tag: 2u8, val: v }
                        },
                        false -> Pair { tag: 3u8, val: 99u64 }
                    }
            }
    };
    out
}
machine f2(a: bool, b: u8, x: u64) -> Pair {
    let out: Pair = match a {
        false -> Pair { tag: 0u8, val: 0u64 },
        true ->
            match b == 0u8 {
                true -> {
                    let v: u64 = make_val(x);
                    Pair { tag: 4u8, val: v }
                },
                false ->
                    match b == 1u8 {
                        true -> {
                            let v: u64 = make_val(x);
                            Pair { tag: 5u8, val: v }
                        },
                        false -> Pair { tag: 6u8, val: 0u64 }
                    }
            }
    };
    out
}
machine pure_nested(s: @[u8], a: bool, b: bool) -> u8 requires s.length >= 4u64 {
    let idx: u64 = match a {
        true -> match b { true -> 1u64, false -> 2u64 },
        false -> 3u64
    };
    s[idx]
}
machine main() -> u8 terminates? {
    mutable arr: [u8; 4];
    arr[2] = 7u8;
    let r1: Pair = f1(true, 1u8, 42u64);
    let r2: Pair = f2(true, 0u8, 11u64);
    let r3: Pair = f2(true, 1u8, 22u64);
    let p: u8 = pure_nested(@arr[0..4], true, false);
    match (r1.tag == 2u8) && (r1.val == 42u64) && (r2.tag == 4u8) && (r2.val == 11u64) &&
        (r3.tag == 5u8) && (r3.val == 22u64) && (p == 7u8) {
        true -> 42u8,
        false -> 1u8
    }
}
"""
    pos_i8_i16_succ = rb"""
const NEG_I8: i8 = -128i8;
const POS_I8: i8 = 127i8;
const NEG_I16: i16 = -32768i16;
const POS_I16: i16 = 32767i16;

machine cmp_i8(a: u8, b: u8) -> i8
    ensures result >= -1i8 && result <= 1i8
{
    match a < b {
        true -> -1i8,
        false -> match a > b { true -> 1i8, false -> 0i8 }
    }
}
machine widen(x: i8, y: i16) -> i64 {
    let a: i32 = x as i32;
    let b: i64 = y as i64;
    match a < 0i32 { true -> b, false -> 0i64 }
}
machine pick_a(s: @[u8], last: u64, idx: u64) -> u8 requires last < s.length {
    match idx < last { true -> s[idx + 1u64], false -> 0u8 }
}
machine pick_b(s: @[u8], last: u64, idx: u64) -> u8 requires last < s.length {
    match idx < last { true -> s[1u64 + idx], false -> 0u8 }
}
machine main() -> u8 terminates? {
    mutable arr: [u8; 4];
    arr[2] = 20u8;
    arr[3] = 22u8;
    let c1: i8 = cmp_i8(1u8, 2u8);
    let c2: i8 = cmp_i8(2u8, 2u8);
    let c3: i8 = cmp_i8(3u8, 2u8);
    let w: i64 = widen(-1i8, -32768i16);
    let pa: u8 = pick_a(@arr[0..4], 3u64, 1u64);
    let pb: u8 = pick_b(@arr[0..4], 3u64, 2u64);
    match (c1 == -1i8) && (c1 < 0i8) && (c2 == 0i8) && (c3 == 1i8) &&
        (NEG_I8 < POS_I8) && (NEG_I16 < POS_I16) && (w == -32768i64) &&
        (pa == 20u8) && (pb == 22u8) {
        true -> 42u8,
        false -> 1u8
    }
}
"""
    neg_nested_outer_add = rb"""
machine main() -> u8 {
    let x: u64 = 1u64 + match true {
        true -> match true {
            true -> { let t: u64 = 1u64; t },
            false -> 2u64
        },
        false -> 3u64
    };
    0u8
}
"""
    neg_nested_inner_add = rb"""
machine main() -> u8 {
    let x: u64 = match true {
        true -> 1u64 + match true {
            true -> { let t: u64 = 1u64; t },
            false -> 2u64
        },
        false -> 3u64
    };
    0u8
}
"""
    neg_nested_call_arg = rb"""
machine id(x: u64) -> u64 { x }
machine main() -> u8 {
    let x: u64 = id(match true {
        true -> match true {
            true -> { let t: u64 = 1u64; t },
            false -> 2u64
        },
        false -> 3u64
    });
    0u8
}
"""
    neg_nested_bad_type = rb"""
machine main() -> u8 {
    let x: u64 = match true {
        false -> 0u64,
        true -> match true {
            true -> { let t: bool = true; t },
            false -> 1u64
        }
    };
    0u8
}
"""
    neg_i8_pos_ovf = b"machine main() -> u8 { let _x: i8 = 128i8; 0u8 }\n"
    neg_i8_neg_ovf = b"machine main() -> u8 { let _x: i8 = -129i8; 0u8 }\n"
    neg_i16_pos_ovf = b"machine main() -> u8 { let _x: i16 = 32768i16; 0u8 }\n"
    neg_i16_neg_ovf = b"machine main() -> u8 { let _x: i16 = -32769i16; 0u8 }\n"
    neg_i8_exit_bad = rb"""
machine bad() -> i8 ensures result >= 0i8 { -1i8 }
machine main() -> u8 { let _x: i8 = bad(); 0u8 }
"""
    neg_i8_add_unsup = rb"""
machine bad(a: i8, b: i8) -> i8 { a + b }
machine main() -> u8 { let _x: i8 = bad(1i8, 2i8); 0u8 }
"""
    neg_succ_nonstrict = rb"""
machine bad(s: @[u8], last: u64, idx: u64) -> u8 requires last < s.length {
    match idx <= last { true -> s[idx + 1u64], false -> 0u8 }
}
machine main() -> u8 { mutable arr: [u8; 3]; bad(@arr[0..3], 2u64, 2u64) }
"""
    neg_succ_weak_outer = rb"""
machine bad(s: @[u8], last: u64, idx: u64) -> u8 requires last <= s.length {
    match idx < last { true -> s[idx + 1u64], false -> 0u8 }
}
machine main() -> u8 { mutable arr: [u8; 3]; bad(@arr[0..3], 3u64, 2u64) }
"""
    neg_succ_plus2 = rb"""
machine bad(s: @[u8], last: u64, idx: u64) -> u8 requires last < s.length {
    match idx < last { true -> s[idx + 2u64], false -> 0u8 }
}
machine main() -> u8 { mutable arr: [u8; 3]; bad(@arr[0..3], 2u64, 1u64) }
"""
    neg_succ_mut_snap = rb"""
machine bad(s: @[u8], last: u64) -> u8 requires last < s.length {
    mutable idx: u64;
    idx = 10u64;
    match idx < 100u64 {
        false -> 0u8,
        true -> {
            let nxt: u64 = idx + 1u64;
            idx = 0u64;
            match idx < last { true -> s[nxt], false -> 0u8 }
        }
    }
}
machine main() -> u8 { mutable arr: [u8; 3]; bad(@arr[0..3], 2u64) }
"""
    return (
        [
            ("nested-block-armed-value-match-in-let",
             encode([("app", 0)], [], [(0, pos_nested)], 0, b"main", paths=["main.omg"])[0], 42),
            ("i8-i16-carriers-and-successor-transitive-slice",
             encode([("app", 0)], [], [(0, pos_i8_i16_succ)], 0, b"main", paths=["main.omg"])[0], 42),
            ("nested-value-match-outer-add",
             encode([("app", 0)], [], [(0, neg_nested_outer_add)], 0, b"main", paths=["main.omg"])[0], 0),
            ("nested-value-match-inner-add",
             encode([("app", 0)], [], [(0, neg_nested_inner_add)], 0, b"main", paths=["main.omg"])[0], 0),
            ("nested-value-match-call-arg",
             encode([("app", 0)], [], [(0, neg_nested_call_arg)], 0, b"main", paths=["main.omg"])[0], 0),
        ],
        [
            ("nested-value-match-bad-arm-type-refused",
             encode([("app", 0)], [], [(0, neg_nested_bad_type)], 0, b"main", paths=["main.omg"])[0], 1),
            ("i8-pos-literal-overflow-refused",
             encode([("app", 0)], [], [(0, neg_i8_pos_ovf)], 0, b"main", paths=["main.omg"])[0], 1),
            ("i8-neg-literal-overflow-refused",
             encode([("app", 0)], [], [(0, neg_i8_neg_ovf)], 0, b"main", paths=["main.omg"])[0], 1),
            ("i16-pos-literal-overflow-refused",
             encode([("app", 0)], [], [(0, neg_i16_pos_ovf)], 0, b"main", paths=["main.omg"])[0], 1),
            ("i16-neg-literal-overflow-refused",
             encode([("app", 0)], [], [(0, neg_i16_neg_ovf)], 0, b"main", paths=["main.omg"])[0], 1),
            ("i8-exit-contract-violated-refused",
             encode([("app", 0)], [], [(0, neg_i8_exit_bad)], 0, b"main", paths=["main.omg"])[0], 2),
            ("i8-add-unsupported-refused",
             encode([("app", 0)], [], [(0, neg_i8_add_unsup)], 0, b"main", paths=["main.omg"])[0], 2),
            ("succ-trans-slice-nonstrict-inner-refused",
             encode([("app", 0)], [], [(0, neg_succ_nonstrict)], 0, b"main", paths=["main.omg"])[0], 2),
            ("succ-trans-slice-weak-outer-refused",
             encode([("app", 0)], [], [(0, neg_succ_weak_outer)], 0, b"main", paths=["main.omg"])[0], 2),
            ("succ-trans-slice-plus2-refused",
             encode([("app", 0)], [], [(0, neg_succ_plus2)], 0, b"main", paths=["main.omg"])[0], 2),
            ("succ-trans-slice-mut-snapshot-refused",
             encode([("app", 0)], [], [(0, neg_succ_mut_snap)], 0, b"main", paths=["main.omg"])[0], 2),
        ],
    )


def shifted_cast_entry_match_binder_and_const_slice_cases():
    pos_shifted_cast = rb"""
machine step(tag: u8, acc: u64) -> u64
    requires tag >= 1u8
    requires tag <= 10u8
    requires acc <= (tag - 1u8) as u64
    ensures result <= 9u64
    terminates?
{
    transition tag <= 9u8 {
        true -> {
            let next_acc: u64 = match tag == 3u8 {
                true -> acc + 1u64,
                _ -> acc
            };
            step(tag + 1u8, next_acc)
        },
        _ -> acc
    }
}
machine shifted_same(a: u64, b: u64) -> u64
    requires b >= 1u64
    requires a <= b - 1u64
{
    a + 1u64
}
machine cast_le(a: u64, b: u8) -> u64
    requires b <= 200u8
    requires a <= b as u64
    ensures result <= 200u64
{
    a
}
machine cast_lt(a: u64, b: u8) -> u64
    requires b <= 200u8
    requires a < b as u64
    ensures result <= 200u64
{
    a + 1u64
}
machine main() -> u8 {
    let s: u64 = step(1u8, 0u64);
    let u: u64 = shifted_same(40u64, 41u64);
    let x: u64 = cast_le(10u64, 10u8);
    let y: u64 = cast_lt(31u64, 32u8);
    match (s == 1u64) && (u == 41u64) && (x + y == 42u64) { true -> 42u8, _ -> 1u8 }
}
"""
    pos_match_binder = rb"""
data Counter { calls: u64; }
machine bump(c: @mutable Counter, v: u64) -> u64 {
    match c.calls < 100u64 {
        true -> { c.calls = c.calls + 1u64; v },
        _ -> v
    }
}
machine signed_binder(x: i32) -> i32 {
    match x {
        0 -> 1,
        -1 -> 2,
        n -> n
    }
}
machine plain_and_reuse(x: u64) -> u64 {
    let a: u64 = match x {
        0u64 -> 1u64,
        n -> match n <= 100u64 { true -> n + 2u64, _ -> 0u64 }
    };
    let b: u64 = match x {
        0u64 -> 0u64,
        n -> match n {
            10u64 -> 20u64,
            m -> m
        }
    };
    match a <= 200u64 && b <= 200u64 { true -> a + b, _ -> 0u64 }
}
machine nested_in_let(flag: bool, x: u64) -> u64 {
    let r: u64 = match flag {
        true -> 1u64,
        _ -> match x {
            0u64 -> 2u64,
            n -> {
                match n <= 100u64 { true -> n + 2u64, _ -> 0u64 }
            }
        }
    };
    r
}
machine main() -> u8 {
    mutable c: Counter;
    let b_ok: bool = match bump(@mutable c, 40u64) {
        0u64 -> false,
        1u64 -> false,
        got -> (got == 40u64) && (c.calls == 1u64)
    };
    let s_ok: bool = signed_binder(42) == 42;
    let p_ok: bool = plain_and_reuse(20u64) == 42u64;
    let n_ok: bool = nested_in_let(false, 40u64) == 42u64;
    match b_ok && s_ok && p_ok && n_ok { true -> 42u8, _ -> 1u8 }
}
"""
    pos_const_slice = rb"""
const DOM: [u8; 6] = "omega!";
machine pick_dom() -> @[u8] {
    @DOM[..]
}
machine sum_slice(s: @[u8], i: u64, acc: u64) -> u64
    requires i <= s.length
    requires acc <= 100000u64
    terminates?
{
    match i < s.length {
        true -> {
            let b: u64 = s[i] as u64;
            match acc <= 99000u64 {
                true -> sum_slice(s, i + 1u64, acc + b),
                _ -> acc
            }
        },
        _ -> acc
    }
}
machine main() -> u8 {
    let full: @[u8] = pick_dom();
    let mid: @[u8] = @DOM[1u64..4u64];
    let lo: u64 = 2u64;
    let hi: u64 = 5u64;
    let dyn_s: @[u8] = @DOM[lo..hi];
    match (full.length == 6u64) && (full[0u64] == 111u8) && (full[5u64] == 33u8) &&
          (mid.length == 3u64) && (mid[0u64] == 109u8) &&
          (dyn_s.length == 3u64) && (dyn_s[0u64] == 101u8) && (dyn_s[2u64] == 97u8) &&
          (sum_slice(@DOM[..], 0u64, 0u64) == 554u64) {
        true -> 42u8,
        _ -> 1u8
    }
}
"""
    neg_narrowing_cast_sub = rb"""
machine bad(a: u8, b: u64) -> u8
    requires b >= 1u64
    requires a <= (b - 1u64) as u8
{ a }
machine main() -> u8 { bad(0u8, 1u64) }
"""
    neg_sub_2 = rb"""
machine bad(a: u64, b: u8) -> u64
    requires b >= 2u8
    requires a <= (b - 2u8) as u64
{ a }
machine main() -> u8 { match bad(0u64, 2u8) == 0u64 { true -> 42u8, _ -> 1u8 } }
"""
    neg_strict_lt_sub_1 = rb"""
machine bad(a: u64, b: u8) -> u64
    requires b >= 1u8
    requires a < (b - 1u8) as u64
{ a }
machine main() -> u8 { match bad(0u64, 2u8) == 0u64 { true -> 42u8, _ -> 1u8 } }
"""
    neg_uncast_cross_le = rb"""
machine bad(a: u64, b: u8) -> u64
    requires a <= b
{ a }
machine main() -> u8 { match bad(0u64, 1u8) == 0u64 { true -> 42u8, _ -> 1u8 } }
"""
    neg_uncast_cross_sub = rb"""
machine bad(a: u64, b: u8) -> u64
    requires a <= b - 1u8
{ a }
machine main() -> u8 { match bad(0u64, 1u8) == 0u64 { true -> 42u8, _ -> 1u8 } }
"""
    neg_wrong_cast_target = rb"""
machine bad(a: u64, b: u8) -> u64
    requires a <= (b - 1u8) as u32
{ a }
machine main() -> u8 { match bad(0u64, 1u8) == 0u64 { true -> 42u8, _ -> 1u8 } }
"""
    neg_caller_zero_tag = rb"""
machine bad(tag: u8, acc: u64) -> u64
    requires acc <= (tag - 1u8) as u64
{ acc }
machine main() -> u8 { match bad(0u8, 0u64) == 0u64 { true -> 42u8, _ -> 1u8 } }
"""
    neg_caller_equal_tag = rb"""
machine bad(tag: u8, acc: u64) -> u64
    requires acc <= (tag - 1u8) as u64
{ acc }
machine main() -> u8 { match bad(1u8, 1u64) == 1u64 { true -> 42u8, _ -> 1u8 } }
"""
    neg_narrow_overflow = rb"""
machine bad(small: u8, big: u64) -> u8
    requires big > small as u64
{ small + 1u8 }
machine main() -> u8 { bad(255u8, 300u64) }
"""
    neg_binder_mutate = rb"""
machine main() -> u8 {
    let x: u64 = 5u64;
    match x { 0u64 -> 1u8, n -> { n = 6u64; 42u8 } }
}
"""
    neg_binder_shadow = rb"""
machine main() -> u8 {
    let n: u64 = 1u64;
    let x: u64 = 5u64;
    match x { 0u64 -> 1u8, n -> 42u8 }
}
"""
    neg_binder_escape = rb"""
machine main() -> u8 {
    let x: u64 = 5u64;
    let y: u64 = match x { 0u64 -> 1u64, n -> n };
    match n == 5u64 { true -> 42u8, _ -> 1u8 }
}
"""
    neg_binder_nonempty_stack = rb"""
machine main() -> u8 {
    let x: u64 = 5u64;
    let y: u64 = 1u64 + match x { 0u64 -> 0u64, n -> n };
    match y == 6u64 { true -> 42u8, _ -> 1u8 }
}
"""
    neg_binder_bool_match = rb"""
machine main() -> u8 {
    let flag: bool = false;
    match flag { true -> 1u8, x -> 42u8 }
}
"""
    neg_binder_const = rb"""
const V: u64 = match 5u64 { 0u64 -> 1u64, n -> n };
machine main() -> u8 { match V == 5u64 { true -> 42u8, _ -> 1u8 } }
"""
    neg_const_slice_mut = rb"""
const DOM: [u8; 4] = "abcd";
machine poke(s: @mutable [u8]) -> u8 { 42u8 }
machine main() -> u8 { poke(@mutable DOM[..]) }
"""
    neg_const_slice_oob = rb"""
const DOM: [u8; 4] = "abcd";
machine rd(s: @[u8]) -> u8 { 42u8 }
machine main() -> u8 { rd(@DOM[0u64..5u64]) }
"""
    neg_const_slice_rev = rb"""
const DOM: [u8; 4] = "abcd";
machine rd(s: @[u8]) -> u8 { 42u8 }
machine main() -> u8 { rd(@DOM[3u64..2u64]) }
"""
    neg_const_slice_dyn_unproved = rb"""
const DOM: [u8; 4] = "abcd";
machine rd(s: @[u8]) -> u8 { 42u8 }
machine f(hi: u64) -> u8 { rd(@DOM[0u64..hi]) }
machine main() -> u8 { f(3u64) }
"""
    return (
        [
            ("shifted-cast-entry-contracts-and-clause-boundary",
             encode([("app", 0)], [], [(0, pos_shifted_cast)], 0, b"main", paths=["main.omg"])[0], 42),
            ("integer-match-named-catchall-binder",
             encode([("app", 0)], [], [(0, pos_match_binder)], 0, b"main", paths=["main.omg"])[0], 42),
            ("const-fixed-array-shared-slices",
             encode([("app", 0)], [], [(0, pos_const_slice)], 0, b"main", paths=["main.omg"])[0], 42),
        ],
        [
            ("shifted-entry-narrowing-cast-refused",
             encode([("app", 0)], [], [(0, neg_narrowing_cast_sub)], 0, b"main", paths=["main.omg"])[0], 2),
            ("shifted-entry-sub-2-refused",
             encode([("app", 0)], [], [(0, neg_sub_2)], 0, b"main", paths=["main.omg"])[0], 2),
            ("shifted-entry-strict-lt-sub-1-refused",
             encode([("app", 0)], [], [(0, neg_strict_lt_sub_1)], 0, b"main", paths=["main.omg"])[0], 2),
            ("cross-width-entry-uncast-le-refused",
             encode([("app", 0)], [], [(0, neg_uncast_cross_le)], 0, b"main", paths=["main.omg"])[0], 2),
            ("cross-width-entry-uncast-sub-refused",
             encode([("app", 0)], [], [(0, neg_uncast_cross_sub)], 0, b"main", paths=["main.omg"])[0], 2),
            ("cross-width-entry-wrong-cast-target-refused",
             encode([("app", 0)], [], [(0, neg_wrong_cast_target)], 0, b"main", paths=["main.omg"])[0], 2),
            ("shifted-entry-caller-zero-tag-refused",
             encode([("app", 0)], [], [(0, neg_caller_zero_tag)], 0, b"main", paths=["main.omg"])[0], 2),
            ("shifted-entry-caller-equal-tag-refused",
             encode([("app", 0)], [], [(0, neg_caller_equal_tag)], 0, b"main", paths=["main.omg"])[0], 2),
            ("cross-width-entry-narrow-overflow-refused",
             encode([("app", 0)], [], [(0, neg_narrow_overflow)], 0, b"main", paths=["main.omg"])[0], 2),
            ("integer-match-binder-mutate-refused",
             encode([("app", 0)], [], [(0, neg_binder_mutate)], 0, b"main", paths=["main.omg"])[0], 1),
            ("integer-match-binder-shadow-refused",
             encode([("app", 0)], [], [(0, neg_binder_shadow)], 0, b"main", paths=["main.omg"])[0], 1),
            ("integer-match-binder-escape-scope-refused",
             encode([("app", 0)], [], [(0, neg_binder_escape)], 0, b"main", paths=["main.omg"])[0], 1),
            ("integer-match-binder-nonempty-stack-refused",
             encode([("app", 0)], [], [(0, neg_binder_nonempty_stack)], 0, b"main", paths=["main.omg"])[0], 2),
            ("boolean-match-named-binder-refused",
             encode([("app", 0)], [], [(0, neg_binder_bool_match)], 0, b"main", paths=["main.omg"])[0], 2),
            ("const-integer-match-binder-refused",
             encode([("app", 0)], [], [(0, neg_binder_const)], 0, b"main", paths=["main.omg"])[0], 2),
            ("const-array-mutable-slice-refused",
             encode([("app", 0)], [], [(0, neg_const_slice_mut)], 0, b"main", paths=["main.omg"])[0], 1),
            ("const-array-oob-static-slice-refused",
             encode([("app", 0)], [], [(0, neg_const_slice_oob)], 0, b"main", paths=["main.omg"])[0], 1),
            ("const-array-reversed-static-slice-refused",
             encode([("app", 0)], [], [(0, neg_const_slice_rev)], 0, b"main", paths=["main.omg"])[0], 1),
            ("const-array-unproved-dynamic-slice-refused",
             encode([("app", 0)], [], [(0, neg_const_slice_dyn_unproved)], 0, b"main", paths=["main.omg"])[0], 2),
        ],
    )


def readonly_call_match_and_guarded_multi_term_sum_cases():
    pos_readonly_match = rb"""
machine bit_for(tag: u8) -> u16
    requires tag >= 1u8 && tag <= 9u8
    terminates?
{
    1u16 << (tag - 1u8)
}
machine tag_class(tag: u8) -> u8
    requires tag >= 1u8 && tag <= 9u8
    terminates?
{
    match (tag & 1u8) == 1u8 { true -> 1u8, _ -> 0u8 }
}
machine count_cond(mask: u16, tag: u8, acc: u64) -> u64
    requires tag >= 1u8 && tag <= 10u8
    requires acc <= (tag - 1u8) as u64
    ensures result <= 9u64
    terminates?
{
    transition tag <= 9u8 {
        true -> {
            let next_acc: u64 = match (mask & bit_for(tag)) != 0u16 {
                true -> acc + 1u64,
                _ -> acc
            };
            count_cond(mask, tag + 1u8, next_acc)
        },
        _ -> acc
    }
}
machine count_subj(tag: u8, acc: u64) -> u64
    requires tag >= 1u8 && tag <= 10u8
    requires acc <= (tag - 1u8) as u64
    ensures result <= 9u64
    terminates?
{
    transition tag <= 9u8 {
        true -> {
            let next_acc: u64 = match tag_class(tag) {
                1u8 -> acc + 1u64,
                _ -> acc
            };
            count_subj(tag + 1u8, next_acc)
        },
        _ -> acc
    }
}
machine main() -> u8 terminates? {
    let a: u64 = count_cond(0b10101u16, 1u8, 0u64);
    let b: u64 = count_subj(1u8, 0u64);
    match a == 3u64 && b == 5u64 { true -> 42u8, _ -> 1u8 }
}
"""
    pos_guarded_sums = rb"""
machine take_narrow(v: u64) -> u64 requires v <= 1048576u64 terminates? { v }
machine take_wide(v: u64) -> u64 requires v <= 5000000000u64 terminates? { v }
machine check_narrow(pool: @[u8], s: u64, l: u64, acc: u64) -> u64
    requires acc <= 1048576u64
    terminates?
{
    match s <= 1048576u64 && l <= 65536u64 && s + l <= pool.length && acc + 8u64 + l <= 1048576u64 {
        true -> {
            let e: u64 = s + l;
            match e > 0u64 {
                true -> take_narrow(acc + 8u64 + l),
                _ -> 0u64
            }
        },
        _ -> 0u64
    }
}
machine check_wide(acc: u64, l: u64) -> u64
    requires acc <= 5000000000u64, l <= 1000000000u64
    terminates?
{
    match acc + 8u64 + l <= 5000000000u64 {
        true -> take_wide(acc + 8u64 + l),
        _ -> 0u64
    }
}
machine main() -> u8 terminates? {
    let buf: [u8; 4] = [1u8, 2u8, 3u8, 4u8];
    let n1: u64 = check_narrow(@buf[..], 1u64, 3u64, 100u64);
    let n2: u64 = check_narrow(@buf[..], 1u64, 3u64, 1048570u64);
    let w1: u64 = check_wide(4000000000u64, 999999992u64);
    let w2: u64 = check_wide(4000000000u64, 999999993u64);
    match n1 == 111u64 && n2 == 0u64 && w1 == 5000000000u64 && w2 == 0u64 {
        true -> 42u8,
        _ -> 1u8
    }
}
"""
    neg_mut_cond = rb"""
machine bump(x: @mutable u64) -> u64 terminates? {
    x = 100u64;
    1u64
}
machine take_small(v: u64) -> u64 requires v <= 10u64 terminates? { v }
machine bad() -> u64 terminates? {
    mutable x: u64 = 5u64;
    let r: u64 = match bump(@mutable x) > 0u64 {
        true -> x,
        _ -> 0u64
    };
    take_small(r)
}
machine main() -> u8 terminates? { (bad() & 255u64) as u8 }
"""
    neg_mut_subj = rb"""
machine bump(x: @mutable u64) -> u64 terminates? {
    x = 100u64;
    1u64
}
machine take_small(v: u64) -> u64 requires v <= 10u64 terminates? { v }
machine bad() -> u64 terminates? {
    mutable x: u64 = 5u64;
    let r: u64 = match bump(@mutable x) {
        1u64 -> x,
        _ -> 0u64
    };
    take_small(r)
}
machine main() -> u8 terminates? { (bad() & 255u64) as u8 }
"""
    neg_call_cond_true_fact = rb"""
machine ro(x: u64) -> u64 terminates? { x & 1u64 }
machine take_small(v: u64) -> u64 requires v <= 10u64 terminates? { v }
machine bad(x: u64) -> u64 terminates? {
    let r: u64 = match ro(x) == 0u64 && x <= 10u64 {
        true -> x,
        _ -> 0u64
    };
    take_small(r)
}
machine main() -> u8 terminates? { (bad(5u64) & 255u64) as u8 }
"""
    neg_call_cond_fallback_fact = rb"""
machine ro(x: u64) -> u64 terminates? { x & 1u64 }
machine take_small(v: u64) -> u64 requires v <= 10u64 terminates? { v }
machine bad(x: u64) -> u64 terminates? {
    let r: u64 = match ro(x) == 0u64 || x > 10u64 {
        true -> 0u64,
        _ -> x
    };
    take_small(r)
}
machine main() -> u8 terminates? { (bad(5u64) & 255u64) as u8 }
"""
    neg_sum_mutable_acc = rb"""
machine take_cap(v: u64) -> u64 requires v <= 100u64 terminates? { v }
machine bad(l: u64) -> u64 requires l <= 50u64 terminates? {
    mutable acc: u64 = 10u64;
    match acc + 8u64 + l <= 100u64 {
        true -> {
            acc = 90u64;
            take_cap(acc + 8u64 + l)
        },
        _ -> 0u64
    }
}
machine main() -> u8 terminates? { (bad(20u64) & 255u64) as u8 }
"""
    neg_sum_off_by_one = rb"""
machine take_cap(v: u64) -> u64 requires v <= 100u64 terminates? { v }
machine bad(acc: u64, l: u64) -> u64 requires acc <= 100u64, l <= 50u64 terminates? {
    match acc + 8u64 + l <= 101u64 {
        true -> take_cap(acc + 8u64 + l),
        _ -> 0u64
    }
}
machine main() -> u8 terminates? { (bad(10u64, 20u64) & 255u64) as u8 }
"""
    neg_wide_off_by_one = rb"""
machine take_wide(v: u64) -> u64 requires v <= 5000000000u64 terminates? { v }
machine bad(acc: u64, l: u64) -> u64 requires acc <= 5000000000u64, l <= 1000000000u64 terminates? {
    match acc + 8u64 + l <= 5000000001u64 {
        true -> take_wide(acc + 8u64 + l),
        _ -> 0u64
    }
}
machine main() -> u8 terminates? { (bad(4000000000u64, 999999993u64) & 255u64) as u8 }
"""
    neg_wide_mutable_acc = rb"""
machine take_wide(v: u64) -> u64 requires v <= 5000000000u64 terminates? { v }
machine bad(l: u64) -> u64 requires l <= 1000000000u64 terminates? {
    mutable acc: u64 = 10u64;
    match acc + 8u64 + l <= 5000000000u64 {
        true -> {
            acc = 4999999990u64;
            take_wide(acc + 8u64 + l)
        },
        _ -> 0u64
    }
}
machine main() -> u8 terminates? { (bad(100u64) & 255u64) as u8 }
"""
    return (
        [
            ("readonly-call-match-condition-and-subject",
             encode([("app", 0)], [], [(0, pos_readonly_match)], 0, b"main", paths=["main.omg"])[0], 42),
            ("guarded-multi-term-sum-ceiling-narrow-and-wide",
             encode([("app", 0)], [], [(0, pos_guarded_sums)], 0, b"main", paths=["main.omg"])[0], 42),
        ],
        [
            ("readonly-match-mutating-call-condition-refused",
             encode([("app", 0)], [], [(0, neg_mut_cond)], 0, b"main", paths=["main.omg"])[0], 2),
            ("readonly-match-mutating-call-subject-refused",
             encode([("app", 0)], [], [(0, neg_mut_subj)], 0, b"main", paths=["main.omg"])[0], 2),
            ("readonly-match-call-condition-true-arm-fact-refused",
             encode([("app", 0)], [], [(0, neg_call_cond_true_fact)], 0, b"main", paths=["main.omg"])[0], 2),
            ("readonly-match-call-condition-fallback-fact-refused",
             encode([("app", 0)], [], [(0, neg_call_cond_fallback_fact)], 0, b"main", paths=["main.omg"])[0], 2),
            ("guarded-three-term-sum-mutable-acc-refused",
             encode([("app", 0)], [], [(0, neg_sum_mutable_acc)], 0, b"main", paths=["main.omg"])[0], 2),
            ("guarded-three-term-sum-off-by-one-refused",
             encode([("app", 0)], [], [(0, neg_sum_off_by_one)], 0, b"main", paths=["main.omg"])[0], 2),
            ("guarded-wide-three-term-sum-off-by-one-refused",
             encode([("app", 0)], [], [(0, neg_wide_off_by_one)], 0, b"main", paths=["main.omg"])[0], 2),
            ("guarded-wide-three-term-sum-mutable-acc-refused",
             encode([("app", 0)], [], [(0, neg_wide_mutable_acc)], 0, b"main", paths=["main.omg"])[0], 2),
        ],
    )


def slice_len_floor_and_endpoint_origin_cases():
    pos_sum_floor = rb"""
machine get_cnt(x: u64) -> u64
    ensures result <= 9u64
    terminates?
{
    match x <= 9u64 { true -> x, _ -> 9u64 }
}
machine copy_head(out: @mutable [u8])
    requires out.length >= 16u64
    terminates?
{
    out[0u64] = 40u8;
    out[15u64] = 2u8;
}
machine write_indirect(x: u64, out: @mutable [u8]) -> u64 terminates? {
    let count: u64 = get_cnt(x);
    let total: u64 = 16u64 + count;
    match out.length >= total {
        true -> {
            copy_head(out);
            total
        },
        _ -> 0u64
    }
}
machine write_direct(x: u64, out: @mutable [u8]) -> u64 terminates? {
    let count: u64 = get_cnt(x);
    match out.length >= 16u64 + count {
        true -> {
            out[8u64] = 7u8;
            16u64 + count
        },
        _ -> 0u64
    }
}
machine main() -> u8 terminates? {
    mutable b: [u8; 32];
    let n1: u64 = write_indirect(3u64, @mutable b[..]);
    let n2: u64 = write_direct(4u64, @mutable b[..]);
    match n1 == 19u64 && n2 == 20u64 && b[0u64] == 40u8 && b[8u64] == 7u8 && b[15u64] == 2u8 {
        true -> 42u8,
        _ -> 1u8
    }
}
"""
    pos_endpoint_origin = rb"""
machine sum_first_last(x: @[u8]) -> u8 terminates? {
    match x.length >= 2u64 {
        true -> (x[0u64] +% x[x.length - 1u64]),
        _ -> 0u8
    }
}
machine slice_window(pool: @[u8], s: u64, l: u64) -> u8 terminates? {
    match s <= 1048576u64 && l <= 65536u64 && s + l <= pool.length {
        true -> {
            let e: u64 = s + l;
            sum_first_last(@pool[s..e])
        },
        _ -> 0u8
    }
}
machine main() -> u8 terminates? {
    let p: [u8; 5] = [10u8, 20u8, 5u8, 22u8, 99u8];
    slice_window(@p[..], 1u64, 3u64)
}
"""
    neg_mut_slice_param = rb"""
machine bad(mutable out: @mutable [u8], short: @mutable [u8]) -> u8 terminates? {
    match out.length >= 16u64 {
        true -> {
            out = short;
            out[8u64]
        },
        _ -> 0u8
    }
}
machine main() -> u8 terminates? {
    mutable a: [u8; 16];
    mutable b: [u8; 2];
    bad(@mutable a[..], @mutable b[..])
}
"""
    neg_rec_offset8 = rb"""
data Pair { a: u64; b: u64; }
machine clobber(r: @mutable Pair) terminates? { r.b = 0u64; }
machine take_big(v: u64) -> u64 requires v >= 16u64 terminates? { v }
machine bad(r: @mutable Pair) -> u64 terminates? {
    match r.b >= 16u64 {
        true -> {
            clobber(r);
            take_big(r.b)
        },
        _ -> 0u64
    }
}
machine main() -> u8 terminates? { mutable p: Pair; p.b = 20u64; (bad(@mutable p) & 255u64) as u8 }
"""
    neg_mut_total = rb"""
machine copy_m(out: @mutable [u8]) requires out.length >= 16u64 terminates? { out[0u64] = 1u8; }
machine bad(count: u64, out: @mutable [u8]) -> u64 requires count <= 10u64 terminates? {
    mutable total: u64 = 16u64 + count;
    total = 0u64;
    match out.length >= total {
        true -> { copy_m(out); 1u64 },
        _ -> 0u64
    }
}
machine main() -> u8 terminates? { mutable b: [u8; 2]; (bad(1u64, @mutable b[..]) & 255u64) as u8 }
"""
    neg_wrap_sum = rb"""
machine copy_m(out: @mutable [u8]) requires out.length >= 16u64 terminates? { out[0u64] = 1u8; }
machine bad(count: u64, out: @mutable [u8]) -> u64 terminates? {
    let total: u64 = 16u64 +% count;
    match out.length >= total {
        true -> { copy_m(out); 1u64 },
        _ -> 0u64
    }
}
machine main() -> u8 terminates? { mutable b: [u8; 2]; (bad(1u64, @mutable b[..]) & 255u64) as u8 }
"""
    neg_sub_floor = rb"""
machine copy_m(out: @mutable [u8]) requires out.length >= 16u64 terminates? { out[0u64] = 1u8; }
machine bad(count: u64, out: @mutable [u8]) -> u64 requires count <= 16u64 terminates? {
    let total: u64 = 16u64 - count;
    match out.length >= total {
        true -> { copy_m(out); 1u64 },
        _ -> 0u64
    }
}
machine main() -> u8 terminates? { mutable b: [u8; 2]; (bad(16u64, @mutable b[..]) & 255u64) as u8 }
"""
    neg_off_by_one_floor = rb"""
machine copy_m(out: @mutable [u8]) requires out.length >= 16u64 terminates? { out[0u64] = 1u8; }
machine bad(count: u64, out: @mutable [u8]) -> u64 requires count <= 10u64 terminates? {
    let total: u64 = 15u64 + count;
    match out.length >= total {
        true -> { copy_m(out); 1u64 },
        _ -> 0u64
    }
}
machine main() -> u8 terminates? { mutable b: [u8; 15]; (bad(0u64, @mutable b[..]) & 255u64) as u8 }
"""
    neg_mut_endpoint = rb"""
machine ok_slice(x: @[u8]) -> bool terminates? { x.length > 0u64 }
machine bad(pool: @[u8], s: u64, l: u64) -> u64 terminates? {
    match s <= 100u64 && l <= 100u64 && s + l <= pool.length {
        true -> {
            mutable e: u64 = s + l;
            e = 999u64;
            match ok_slice(@pool[s..e]) { true -> 1u64, _ -> 0u64 }
        },
        _ -> 0u64
    }
}
machine main() -> u8 terminates? { let p: [u8; 4] = [1u8, 2u8, 3u8, 4u8]; (bad(@p[..], 1u64, 2u64) & 255u64) as u8 }
"""
    neg_mut_addend = rb"""
machine ok_slice(x: @[u8]) -> bool terminates? { x.length > 0u64 }
machine bad(pool: @[u8], l: u64) -> u64 requires l <= 10u64 terminates? {
    mutable s: u64 = 100u64;
    let e: u64 = s + l;
    s = 0u64;
    match s + l <= pool.length {
        true -> match ok_slice(@pool[s..e]) { true -> 1u64, _ -> 0u64 },
        _ -> 0u64
    }
}
machine main() -> u8 terminates? { let p: [u8; 4] = [1u8, 2u8, 3u8, 4u8]; (bad(@p[..], 2u64) & 255u64) as u8 }
"""
    neg_inclusive_strict_read = rb"""
machine bad(pool: @[u8], s: u64, l: u64) -> u8 terminates? {
    match s <= 100u64 && l <= 100u64 && s + l <= pool.length {
        true -> {
            let e: u64 = s + l;
            pool[e]
        },
        _ -> 0u8
    }
}
machine main() -> u8 terminates? { let p: [u8; 4] = [1u8, 2u8, 3u8, 4u8]; bad(@p[..], 2u64, 2u64) }
"""
    return (
        [
            ("unsigned-sum-floor-slice-length-and-copy-call",
             encode([("app", 0)], [], [(0, pos_sum_floor)], 0, b"main", paths=["main.omg"])[0], 42),
            ("slice-subrange-immutable-sum-local-endpoint",
             encode([("app", 0)], [], [(0, pos_endpoint_origin)], 0, b"main", paths=["main.omg"])[0], 42),
        ],
        [
            ("mutable-slice-param-rebound-length-refused",
             encode([("app", 0)], [], [(0, neg_mut_slice_param)], 0, b"main", paths=["main.omg"])[0], 1),
            ("mutable-record-offset8-field-clobbered-refused",
             encode([("app", 0)], [], [(0, neg_rec_offset8)], 0, b"main", paths=["main.omg"])[0], 2),
            ("mutable-total-clobbered-before-slice-floor-refused",
             encode([("app", 0)], [], [(0, neg_mut_total)], 0, b"main", paths=["main.omg"])[0], 2),
            ("wrapping-sum-slice-floor-refused",
             encode([("app", 0)], [], [(0, neg_wrap_sum)], 0, b"main", paths=["main.omg"])[0], 2),
            ("subtraction-slice-floor-refused",
             encode([("app", 0)], [], [(0, neg_sub_floor)], 0, b"main", paths=["main.omg"])[0], 2),
            ("off-by-one-sum-slice-floor-refused",
             encode([("app", 0)], [], [(0, neg_off_by_one_floor)], 0, b"main", paths=["main.omg"])[0], 2),
            ("mutable-subrange-endpoint-clobbered-refused",
             encode([("app", 0)], [], [(0, neg_mut_endpoint)], 0, b"main", paths=["main.omg"])[0], 2),
            ("mutable-subrange-addend-clobbered-refused",
             encode([("app", 0)], [], [(0, neg_mut_addend)], 0, b"main", paths=["main.omg"])[0], 2),
            ("inclusive-sum-local-for-strict-slice-read-refused",
             encode([("app", 0)], [], [(0, neg_inclusive_strict_read)], 0, b"main", paths=["main.omg"])[0], 2),
        ],
    )


def mut_slice_write_after_call_and_zero_length_array_cases():
    pos_mut_slice_after_call = rb"""
const VER: u32 = 42u32;
machine to_le(v: u32) -> [u8; 4] { [(v & 255u32) as u8, 0u8, 0u8, 0u8] }
machine get_cnt(x: u64) -> u64 ensures result <= 9u64 terminates? { match x <= 9u64 { true -> x, _ -> 9u64 } }
machine copy_head(out: @mutable [u8]) requires out.length >= 16u64 terminates? { out[0u64] = 1u8; }
machine encode(x: u64, out: @mutable [u8]) -> u64 terminates? {
    let count: u64 = get_cnt(x);
    let total: u64 = 16u64 + count;
    match out.length >= total {
        true -> {
            copy_head(out);
            let vb: [u8; 4] = to_le(VER);
            out[8u64] = vb[0u64];
            total
        },
        _ -> 0u64
    }
}
machine main() -> u8 terminates? {
    mutable b: [u8; 32];
    let n: u64 = encode(3u64, @mutable b[..]);
    match n == 19u64 && b[0u64] == 1u8 && b[8u64] == 42u8 { true -> 42u8, _ -> 1u8 }
}
"""
    pos_zero_arrays = rb"""
const EMPTY_ARR: [u8; 0] = [];
const EMPTY_STR: [u8; 0] = "";
machine slice_len(s: @[u8]) -> u64 terminates? { s.length }
machine main() -> u8 terminates? {
    let loc: [u8; 0] = [];
    let a: u64 = slice_len(@loc[..]);
    let b: u64 = slice_len(@EMPTY_ARR[..]);
    let c: u64 = slice_len(@EMPTY_STR[..]);
    let d: u64 = slice_len(@loc as @[u8]);
    match a == 0u64 && b == 0u64 && c == 0u64 && d == 0u64 { true -> 42u8, _ -> 1u8 }
}
"""
    neg_loc_lit_idx = rb"""
machine main() -> u8 terminates? {
    let e: [u8; 0] = [];
    e[0u64]
}
"""
    neg_loc_dyn_idx = rb"""
machine bad(i: u64) -> u8 terminates? {
    let e: [u8; 0] = [];
    match i == 0u64 { true -> e[i], _ -> 0u8 }
}
machine main() -> u8 terminates? { bad(0u64) }
"""
    neg_const_lit_idx = rb"""
const E: [u8; 0] = [];
machine main() -> u8 terminates? { E[0u64] }
"""
    neg_const_dyn_idx = rb"""
const E: [u8; 0] = [];
machine bad(i: u64) -> u8 terminates? {
    match i == 0u64 { true -> E[i], _ -> 0u8 }
}
machine main() -> u8 terminates? { bad(0u64) }
"""
    neg_loc_oob_slice = rb"""
machine take(s: @[u8]) -> u64 terminates? { s.length }
machine main() -> u8 terminates? {
    let e: [u8; 0] = [];
    (take(@e[0u64..1u64]) & 255u64) as u8
}
"""
    neg_const_oob_slice = rb"""
const E: [u8; 0] = [];
machine take(s: @[u8]) -> u64 terminates? { s.length }
machine main() -> u8 terminates? { (take(@E[0u64..1u64]) & 255u64) as u8 }
"""
    neg_loc_dyn_slice = rb"""
machine take(s: @[u8]) -> u64 terminates? { s.length }
machine bad(n: u64) -> u64 terminates? {
    let e: [u8; 0] = [];
    take(@e[0u64..n])
}
machine main() -> u8 terminates? { (bad(1u64) & 255u64) as u8 }
"""
    neg_zero_nonempty = rb"""
machine main() -> u8 terminates? { let e: [u8; 0] = [1u8]; 42u8 }
"""
    neg_nonempty_zero = rb"""
machine main() -> u8 terminates? { let e: [u8; 1] = []; 42u8 }
"""
    neg_mut_write_exact = rb"""
machine copy_m(out: @mutable [u8]) requires out.length >= 16u64 terminates? { out[0u64] = 1u8; }
machine bad(out: @mutable [u8]) -> u64 terminates? {
    match out.length >= 16u64 {
        true -> { copy_m(out); out[16u64] = 1u8; 16u64 },
        _ -> 0u64
    }
}
machine main() -> u8 terminates? { mutable b: [u8; 16]; (bad(@mutable b[..]) & 255u64) as u8 }
"""
    return (
        [
            ("mutable-slice-write-after-call-under-sum-floor",
             encode([("app", 0)], [], [(0, pos_mut_slice_after_call)], 0, b"main", paths=["main.omg"])[0], 42),
            ("zero-length-fixed-and-const-arrays-with-slices",
             encode([("app", 0)], [], [(0, pos_zero_arrays)], 0, b"main", paths=["main.omg"])[0], 42),
        ],
        [
            ("local-zero-array-literal-index-refused",
             encode([("app", 0)], [], [(0, neg_loc_lit_idx)], 0, b"main", paths=["main.omg"])[0], 2),
            ("local-zero-array-dynamic-guarded-index-refused",
             encode([("app", 0)], [], [(0, neg_loc_dyn_idx)], 0, b"main", paths=["main.omg"])[0], 2),
            ("const-zero-array-literal-index-refused",
             encode([("app", 0)], [], [(0, neg_const_lit_idx)], 0, b"main", paths=["main.omg"])[0], 1),
            ("const-zero-array-dynamic-guarded-index-refused",
             encode([("app", 0)], [], [(0, neg_const_dyn_idx)], 0, b"main", paths=["main.omg"])[0], 1),
            ("local-zero-array-oob-static-slice-refused",
             encode([("app", 0)], [], [(0, neg_loc_oob_slice)], 0, b"main", paths=["main.omg"])[0], 1),
            ("const-zero-array-oob-static-slice-refused",
             encode([("app", 0)], [], [(0, neg_const_oob_slice)], 0, b"main", paths=["main.omg"])[0], 1),
            ("local-zero-array-unproved-dynamic-slice-refused",
             encode([("app", 0)], [], [(0, neg_loc_dyn_slice)], 0, b"main", paths=["main.omg"])[0], 2),
            ("zero-array-nonempty-literal-refused",
             encode([("app", 0)], [], [(0, neg_zero_nonempty)], 0, b"main", paths=["main.omg"])[0], 1),
            ("nonempty-array-empty-literal-refused",
             encode([("app", 0)], [], [(0, neg_nonempty_zero)], 0, b"main", paths=["main.omg"])[0], 1),
            ("mutable-slice-write-at-exact-length-after-call-refused",
             encode([("app", 0)], [], [(0, neg_mut_write_exact)], 0, b"main", paths=["main.omg"])[0], 2),
        ],
    )



def match_diff_upper_difference_ranking_and_arm_tail_calls_cases():
    pos_match_diff = rb"""
machine claim_chunk(start: u64, total: u64, step: u64) -> u64 {
    let eff: u64 = match step == 0u64 { true -> 1u64, _ -> step };
    match start >= total {
        true -> total,
        _ -> {
            let rem: u64 = total - start;
            let take: u64 = match eff < rem { true -> eff, _ -> rem };
            start + take
        }
    }
}
machine claim_swapped(start: u64, total: u64, eff: u64) -> u64 {
    match start >= total {
        true -> total,
        _ -> {
            let rem: u64 = total - start;
            let take: u64 = match rem <= eff { true -> rem, _ -> eff };
            take + start
        }
    }
}
machine slice_tail_sum(src: @[u8], start: u64, step: u64) -> u64 {
    match start <= src.length {
        true -> {
            let rem: u64 = src.length - start;
            let take: u64 = match step < rem { true -> step, _ -> rem };
            let end_direct: u64 = start + rem;
            let end_clamped: u64 = start + take;
            let sub: @[u8] = @src[start..end_clamped];
            match end_direct == src.length { true -> sub.length, _ -> 99u64 }
        },
        _ -> 0u64
    }
}
public machine main() -> u8 {
    let a: u64 = claim_chunk(0u64, 10u64, 4u64);
    let b: u64 = claim_chunk(8u64, 10u64, 4u64);
    let c: u64 = claim_swapped(6u64, 10u64, 7u64);
    let d: u64 = claim_swapped(2u64, 10u64, 3u64);
    let buf: [u8; 5] = [1u8, 2u8, 3u8, 4u8, 5u8];
    let e: u64 = slice_tail_sum(@buf[..], 2u64, 10u64);
    let f: u64 = slice_tail_sum(@buf[..], 1u64, 2u64);
    match a == 4u64 && b == 10u64 && c == 10u64 && d == 5u64 && e == 3u64 && f == 2u64 {
        true -> 42u8,
        _ -> 1u8
    }
}
"""
    pos_diff_rank = rb"""
const LIMIT_CONST: u64 = 6u64;
machine sum_to_lit(i: u64, acc: u64) -> u64
    requires i <= 8u64
    terminates by 8u64 - i
{
    transition i < 8u64 {
        true -> sum_to_lit(i + 1u64, acc +% i),
        _ -> acc
    }
}
machine sum_to_const(i: u64, acc: u64) -> u64
    requires i <= LIMIT_CONST
    terminates by LIMIT_CONST - i
{
    transition i < LIMIT_CONST {
        true -> sum_to_const(i + 1u64, acc +% i),
        _ -> acc
    }
}
machine sum_to_param(limit: u64, i: u64, acc: u64) -> u64
    requires i <= limit
    terminates by limit - i
{
    transition i < limit {
        true -> sum_to_param(limit, i + 1u64, acc +% i),
        _ -> acc
    }
}
machine shrink_hi(lo: u64, hi: u64, acc: u64) -> u64
    requires lo <= hi
    terminates by hi - lo
{
    transition hi > lo {
        true -> shrink_hi(lo, hi - 1u64, acc +% hi),
        _ -> acc
    }
}
machine copy_slice(out: @mutable [u8], pos: u64, src: @[u8], i: u64) -> u64
    requires i <= src.length
    terminates by src.length - i
{
    transition i < src.length {
        true -> match pos < out.length {
            true -> {
                out[pos] = src[i];
                copy_slice(out, pos + 1u64, src, i + 1u64)
            },
            _ -> pos
        },
        _ -> pos
    }
}
machine match_expr_tail(src: @[u8], i: u64) -> u64
    requires i <= src.length
    terminates by src.length - i
{
    transition i < src.length {
        true -> match src[i] != 0u8 {
            true -> match_expr_tail(src, i + 1u64),
            _ -> i
        },
        _ -> i
    }
}
public machine main() -> u8 {
    let a: u64 = sum_to_lit(0u64, 0u64);
    let b: u64 = sum_to_const(0u64, 0u64);
    let c: u64 = sum_to_param(5u64, 0u64, 0u64);
    let d: u64 = shrink_hi(2u64, 5u64, 0u64);
    mutable out: [u8; 4] = [0u8, 0u8, 0u8, 0u8];
    let src: [u8; 3] = [10u8, 20u8, 0u8];
    let n: u64 = copy_slice(@mutable out[..], 0u64, @src[..], 0u64);
    let z: u64 = match_expr_tail(@src[..], 0u64);
    match a == 28u64 && b == 15u64 && c == 10u64 && d == 12u64 &&
          n == 3u64 && out[0u64] == 10u8 && out[1u64] == 20u8 && z == 2u64 {
        true -> 42u8,
        _ -> 1u8
    }
}
"""
    neg_match_wrong_dir = rb"""
machine bad(start: u64, total: u64, eff: u64) -> u64 {
    match start >= total {
        true -> total,
        _ -> {
            let rem: u64 = total - start;
            let take: u64 = match eff > rem { true -> eff, _ -> rem };
            start + take
        }
    }
}
public machine main() -> u8 { let _x: u64 = bad(1u64, 10u64, 5u64); 42u8 }
"""
    neg_match_mut_start = rb"""
machine bad(s0: u64, total: u64, eff: u64) -> u64 {
    mutable start: u64 = s0;
    match start >= total {
        true -> total,
        _ -> {
            let rem: u64 = total - start;
            let take: u64 = match eff < rem { true -> eff, _ -> rem };
            start = total;
            start + take
        }
    }
}
public machine main() -> u8 { let _x: u64 = bad(1u64, 10u64, 5u64); 42u8 }
"""
    neg_match_mut_take = rb"""
machine bad(start: u64, total: u64, eff: u64) -> u64 {
    match start >= total {
        true -> total,
        _ -> {
            let rem: u64 = total - start;
            mutable take: u64 = match eff < rem { true -> eff, _ -> rem };
            take = total;
            start + take
        }
    }
}
public machine main() -> u8 { let _x: u64 = bad(1u64, 10u64, 5u64); 42u8 }
"""
    neg_match_wrong_sub = rb"""
machine bad(start: u64, other: u64, total: u64, eff: u64) -> u64 {
    match other >= total {
        true -> total,
        _ -> {
            let rem: u64 = total - other;
            let take: u64 = match eff < rem { true -> eff, _ -> rem };
            start + take
        }
    }
}
public machine main() -> u8 { let _x: u64 = bad(1u64, 1u64, 10u64, 5u64); 42u8 }
"""
    neg_direct_diff_strict_idx = rb"""
machine bad(src: @[u8], start: u64) -> u8 {
    match start < src.length {
        true -> {
            let rem: u64 = src.length - start;
            let end: u64 = start + rem;
            src[end]
        },
        _ -> 0u8
    }
}
public machine main() -> u8 { let a: [u8; 2] = [1u8, 2u8]; bad(@a[..], 0u64) }
"""
    neg_rank_const_no_req = rb"""
machine loop_bad(i: u64) -> u64
    terminates by 16u64 - i
{
    transition i < 16u64 {
        true -> loop_bad(i + 1u64),
        _ -> i
    }
}
public machine main() -> u8 { let _x: u64 = loop_bad(0u64); 42u8 }
"""
    neg_rank_param_no_req = rb"""
machine loop_bad(limit: u64, i: u64) -> u64
    terminates by limit - i
{
    transition i < limit {
        true -> loop_bad(limit, i + 1u64),
        _ -> i
    }
}
public machine main() -> u8 { let _x: u64 = loop_bad(10u64, 0u64); 42u8 }
"""
    neg_rank_slice_no_req = rb"""
machine loop_bad(src: @[u8], i: u64) -> u64
    terminates by src.length - i
{
    transition i < src.length {
        true -> loop_bad(src, i + 1u64),
        _ -> i
    }
}
public machine main() -> u8 { let a: [u8; 2] = [1u8, 2u8]; let _x: u64 = loop_bad(@a[..], 0u64); 42u8 }
"""
    neg_rank_slice_stalled = rb"""
machine loop_bad(src: @[u8], i: u64) -> u64
    requires i <= src.length
    terminates by src.length - i
{
    transition i < src.length {
        true -> loop_bad(src, i),
        _ -> i
    }
}
public machine main() -> u8 { let a: [u8; 2] = [1u8, 2u8]; let _x: u64 = loop_bad(@a[..], 0u64); 42u8 }
"""
    neg_rank_slice_swapped = rb"""
machine loop_bad(a: @[u8], b: @[u8], i: u64) -> u64
    requires i <= a.length && i <= b.length
    terminates by a.length - i
{
    transition i < a.length && i < b.length {
        true -> loop_bad(b, a, i + 1u64),
        _ -> i
    }
}
public machine main() -> u8 { let x: [u8; 2] = [1u8, 2u8]; let _r: u64 = loop_bad(@x[..], @x[..], 0u64); 42u8 }
"""
    neg_rank_shrink_stalled = rb"""
machine loop_bad(lo: u64, hi: u64) -> u64
    requires lo <= hi
    terminates by hi - lo
{
    transition hi > lo {
        true -> loop_bad(lo, hi),
        _ -> lo
    }
}
public machine main() -> u8 { let _x: u64 = loop_bad(0u64, 5u64); 42u8 }
"""
    neg_nontail_arm_call = rb"""
machine bad(src: @[u8], i: u64) -> u64
    requires i <= src.length
    terminates by src.length - i
{
    transition i < src.length {
        true -> {
            1u64 +% bad(src, i + 1u64)
        },
        _ -> 0u64
    }
}
public machine main() -> u8 { let a: [u8; 2] = [1u8, 2u8]; let _x: u64 = bad(@a[..], 0u64); 42u8 }
"""
    neg_nonterminal_match_call = rb"""
machine bad(src: @[u8], i: u64) -> u64
    requires i <= src.length
    terminates by src.length - i
{
    let x: u64 = match i < src.length {
        true -> bad(src, i + 1u64),
        _ -> 0u64
    };
    x +% 1u64
}
public machine main() -> u8 { let a: [u8; 2] = [1u8, 2u8]; let _x: u64 = bad(@a[..], 0u64); 42u8 }
"""
    neg_tail_local_borrow = rb"""
machine bad(src: @[u8], i: u64) -> u64
    requires i <= src.length
    terminates by src.length - i
{
    transition i < src.length {
        true -> {
            let local_arr: [u8; 2] = [1u8, 2u8];
            bad(@local_arr[..], 0u64)
        },
        _ -> 0u64
    }
}
public machine main() -> u8 { let a: [u8; 2] = [1u8, 2u8]; let _x: u64 = bad(@a[..], 0u64); 42u8 }
"""
    return (
        [
            ("match-and-direct-exact-subtraction-upper-bounds",
             encode([("app", 0)], [], [(0, pos_match_diff)], 0, b"main", paths=["main.omg"])[0], 42),
            ("difference-termination-measures-and-arm-tail-calls",
             encode([("app", 0)], [], [(0, pos_diff_rank)], 0, b"main", paths=["main.omg"])[0], 42),
        ],
        [
            ("match-diff-wrong-direction-refused",
             encode([("app", 0)], [], [(0, neg_match_wrong_dir)], 0, b"main", paths=["main.omg"])[0], 2),
            ("match-diff-mutable-start-refused",
             encode([("app", 0)], [], [(0, neg_match_mut_start)], 0, b"main", paths=["main.omg"])[0], 2),
            ("match-diff-mutable-take-refused",
             encode([("app", 0)], [], [(0, neg_match_mut_take)], 0, b"main", paths=["main.omg"])[0], 2),
            ("match-diff-wrong-subtrahend-refused",
             encode([("app", 0)], [], [(0, neg_match_wrong_sub)], 0, b"main", paths=["main.omg"])[0], 2),
            ("direct-diff-strict-slice-index-refused",
             encode([("app", 0)], [], [(0, neg_direct_diff_strict_idx)], 0, b"main", paths=["main.omg"])[0], 2),
            ("difference-rank-const-missing-requires-refused",
             encode([("app", 0)], [], [(0, neg_rank_const_no_req)], 0, b"main", paths=["main.omg"])[0], 1),
            ("difference-rank-param-missing-requires-refused",
             encode([("app", 0)], [], [(0, neg_rank_param_no_req)], 0, b"main", paths=["main.omg"])[0], 1),
            ("difference-rank-slice-missing-requires-refused",
             encode([("app", 0)], [], [(0, neg_rank_slice_no_req)], 0, b"main", paths=["main.omg"])[0], 1),
            ("difference-rank-slice-stalled-refused",
             encode([("app", 0)], [], [(0, neg_rank_slice_stalled)], 0, b"main", paths=["main.omg"])[0], 2),
            ("difference-rank-slice-swapped-refused",
             encode([("app", 0)], [], [(0, neg_rank_slice_swapped)], 0, b"main", paths=["main.omg"])[0], 2),
            ("difference-rank-shrink-stalled-refused",
             encode([("app", 0)], [], [(0, neg_rank_shrink_stalled)], 0, b"main", paths=["main.omg"])[0], 2),
            ("nontail-arm-recursive-call-refused",
             encode([("app", 0)], [], [(0, neg_nontail_arm_call)], 0, b"main", paths=["main.omg"])[0], 2),
            ("nonterminal-match-recursive-call-refused",
             encode([("app", 0)], [], [(0, neg_nonterminal_match_call)], 0, b"main", paths=["main.omg"])[0], 2),
            ("tail-arm-call-borrowing-local-refused",
             encode([("app", 0)], [], [(0, neg_tail_local_borrow)], 0, b"main", paths=["main.omg"])[0], 2),
        ],
    )


def guarded_place_snapshot_joined_match_diff_order_and_literal_set_cases():
    pos_snap = b"""
data Cursor [copy] { offset: u64; other: u64; }
machine read_step(encoded: @[u8], cursor: @mutable Cursor) -> u8 {
    match cursor.offset < encoded.length {
        true -> {
            let p: u64 = cursor.offset;
            let b: u8 = encoded[p];
            cursor.offset = p + 1u64;
            b
        },
        _ -> 0u8
    }
}
machine main() -> u8 {
    mutable c: Cursor = Cursor { offset: 0u64, other: 0u64 };
    let b0: u8 = read_step("AB", @mutable c);
    let b1: u8 = read_step("AB", @mutable c);
    let b2: u8 = read_step("AB", @mutable c);
    match b0 == 65u8 && b1 == 66u8 && b2 == 0u8 && c.offset == 2u64 { true -> 42, _ -> 1 }
}
"""
    pos_joined_diff = b"""
machine need_le56(x: u64, limit: u64) -> u64
    requires limit <= 64u64 && x <= limit
{ x }
machine sum_chunks(data: @[u8], pos: u64) -> u64
    requires pos <= data.length
    terminates by data.length - pos
{
    transition data.length - pos >= 4u64 {
        true -> sum_chunks(data, pos + 4u64),
        _ -> pos
    }
}
machine clamp_and_index(s: @[u8], a: u64) -> u8
    requires s.length >= 64u64
{
    mutable touched: u64 = 0u64;
    let bl2: u64 = match a > 56u64 {
        true -> { touched = 1u64; 0u64 },
        _ -> a
    };
    let ok_val: u64 = need_le56(bl2, 56u64);
    let idx: u64 = match a < s.length {
        true -> { touched = 2u64; a },
        _ -> 0u64
    };
    let byte_val: u8 = s[idx];
    let end_pos: u64 = sum_chunks(s, 0u64);
    match ok_val == 0u64 && byte_val == 65u8 && end_pos == 64u64 && touched >= 1u64 { true -> 42, _ -> 1 }
}
machine main() -> u8 {
    clamp_and_index("AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA", 60u64)
}
"""
    pos_lit_set = b"""
machine use_radix(r: u8) -> u8
    requires r == 2u8 || r == 8u8 || r == 10u8 || r == 16u8
{
    let q: u64 = 100u64 / (r as u64);
    (q as u8) + r
}
machine fwd_subset(r: u8) -> u8
    requires r == 2u8 || r == 16u8
{
    use_radix(r)
}
machine pick_joined(k: u8) -> u8 {
    mutable t: u8 = 0u8;
    let r: u8 = match k == 0u8 {
        true -> { t = 1u8; 8u8 },
        _ -> 10u8
    };
    use_radix(r)
}
machine main() -> u8 {
    let a: u8 = fwd_subset(2u8);
    let b: u8 = fwd_subset(16u8);
    let c: u8 = pick_joined(0u8);
    let d: u8 = pick_joined(1u8);
    match a == 52u8 && b == 22u8 && c == 20u8 && d == 20u8 { true -> 42, _ -> 1 }
}
"""
    neg_mut_before_idx = b"""
data C { offset: u64; other: u64; }
machine f(s: @[u8], c: @mutable C) -> u8 {
    match c.offset < s.length {
        true -> { c.offset = 999u64; let p: u64 = c.offset; s[p] },
        _ -> 0u8
    }
}
machine main() -> u8 { mutable c: C = C { offset: 0u64, other: 0u64 }; f("ab", @mutable c) }
"""
    neg_mut_before_add = b"""
data C { offset: u64; other: u64; }
machine f(s: @[u8], c: @mutable C) -> u64 {
    match c.offset < s.length {
        true -> { c.offset = 18446744073709551615u64; let p: u64 = c.offset; p + 1u64 },
        _ -> 0u64
    }
}
machine main() -> u8 { mutable c: C = C { offset: 0u64, other: 0u64 }; let _x: u64 = f("ab", @mutable c); 42 }
"""
    neg_mut_local = b"""
data C { offset: u64; other: u64; }
machine f(s: @[u8], c: @mutable C) -> u8 {
    match c.offset < s.length {
        true -> { mutable p: u64 = c.offset; p = 999u64; s[p] },
        _ -> 0u8
    }
}
machine main() -> u8 { mutable c: C = C { offset: 0u64, other: 0u64 }; f("ab", @mutable c) }
"""
    neg_mut_slice = b"""
data C { offset: u64; other: u64; }
machine f(s: @[u8], c: @mutable C) -> u8 {
    mutable sl: @[u8] = s;
    match c.offset < sl.length {
        true -> { let p: u64 = c.offset; sl = ""; sl[p] },
        _ -> 0u8
    }
}
machine main() -> u8 { mutable c: C = C { offset: 0u64, other: 0u64 }; f("ab", @mutable c) }
"""
    neg_inclusive = b"""
data C { offset: u64; other: u64; }
machine f(s: @[u8], c: @mutable C) -> u8 {
    match c.offset <= s.length {
        true -> { let p: u64 = c.offset; s[p] },
        _ -> 0u8
    }
}
machine main() -> u8 { mutable c: C = C { offset: 0u64, other: 0u64 }; f("ab", @mutable c) }
"""
    neg_unrelated = b"""
data C { offset: u64; other: u64; }
machine f(s: @[u8], c: @mutable C) -> u8 {
    match c.other < s.length {
        true -> { let p: u64 = c.offset; s[p] },
        _ -> 0u8
    }
}
machine main() -> u8 { mutable c: C = C { offset: 0u64, other: 0u64 }; f("ab", @mutable c) }
"""
    neg_joined_arm_hi = b"""
machine need56(x: u64) -> u64 requires x <= 56u64 { x }
machine f(a: u64) -> u64 {
    mutable t: u64 = 0u64;
    let bl2: u64 = match a > 56u64 {
        true -> { t = 1u64; 57u64 },
        _ -> a
    };
    need56(bl2)
}
machine main() -> u8 { let _x: u64 = f(10u64); 42 }
"""
    neg_joined_fallback = b"""
machine need56(x: u64) -> u64 requires x <= 56u64 { x }
machine f(a: u64) -> u64 {
    mutable t: u64 = 0u64;
    let bl2: u64 = match a > 57u64 {
        true -> { t = 1u64; 0u64 },
        _ -> a
    };
    need56(bl2)
}
machine main() -> u8 { let _x: u64 = f(10u64); 42 }
"""
    neg_joined_mut = b"""
machine need56(x: u64) -> u64 requires x <= 56u64 { x }
machine f(a: u64) -> u64 {
    mutable t: u64 = 0u64;
    mutable bl2: u64 = match a > 56u64 {
        true -> { t = 1u64; 0u64 },
        _ -> a
    };
    bl2 = 64u64;
    need56(bl2)
}
machine main() -> u8 { let _x: u64 = f(10u64); 42 }
"""
    neg_diff_zero = b"""
machine loop(data: @[u8], pos: u64) -> u64
    requires pos <= data.length
    terminates by data.length - pos
{
    transition data.length - pos >= 0u64 {
        true -> loop(data, pos + 1u64),
        _ -> pos
    }
}
machine main() -> u8 { let _x: u64 = loop("abc", 0u64); 42 }
"""
    neg_diff_fallback = b"""
machine loop(data: @[u8], pos: u64) -> u64
    requires pos <= data.length
    terminates by data.length - pos
{
    transition data.length - pos >= 64u64 {
        true -> pos,
        _ -> loop(data, pos + 1u64)
    }
}
machine main() -> u8 { let _x: u64 = loop("abc", 0u64); 42 }
"""
    neg_lit_hull = b"""
machine use_radix(r: u8) -> u8
    requires r == 2u8 || r == 8u8 || r == 10u8 || r == 16u8
{ r }
machine main() -> u8 { use_radix(12u8) }
"""
    neg_lit_superset = b"""
machine narrow(r: u8) -> u8
    requires r == 2u8 || r == 10u8 || r == 16u8
{ r }
machine wide(r: u8) -> u8
    requires r == 2u8 || r == 8u8 || r == 10u8 || r == 16u8
{ narrow(r) }
machine main() -> u8 { wide(2u8) }
"""
    neg_lit_mixed = b"""
machine bad(a: u8, b: u8) -> u8
    requires a == 2u8 || b == 8u8 || a == 16u8
{ a }
machine main() -> u8 { bad(2u8, 8u8) }
"""
    neg_lit_joined = b"""
machine use_radix(r: u8) -> u8
    requires r == 2u8 || r == 8u8 || r == 10u8 || r == 16u8
{ r }
machine pick(k: u8) -> u8 {
    mutable t: u8 = 0u8;
    let r: u8 = match k == 0u8 {
        true -> { t = 1u8; 12u8 },
        _ -> 10u8
    };
    use_radix(r)
}
machine main() -> u8 { pick(0u8) }
"""
    return (
        [
            ("guarded-place-snapshot-index-and-u64-add",
             encode([("app", 0)], [], [(0, pos_snap)], 0, b"main", paths=["main.omg"])[0], 42),
            ("joined-match-interval-word-slice-and-diff-ordered-rank",
             encode([("app", 0)], [], [(0, pos_joined_diff)], 0, b"main", paths=["main.omg"])[0], 42),
            ("nway-literal-set-entry-bounds-and-subset-forwarding",
             encode([("app", 0)], [], [(0, pos_lit_set)], 0, b"main", paths=["main.omg"])[0], 42),
        ],
        [
            ("guarded-place-mutated-before-snapshot-index-refused",
             encode([("app", 0)], [], [(0, neg_mut_before_idx)], 0, b"main", paths=["main.omg"])[0], 2),
            ("guarded-place-mutated-before-snapshot-add-refused",
             encode([("app", 0)], [], [(0, neg_mut_before_add)], 0, b"main", paths=["main.omg"])[0], 2),
            ("guarded-place-mutable-snapshot-local-refused",
             encode([("app", 0)], [], [(0, neg_mut_local)], 0, b"main", paths=["main.omg"])[0], 2),
            ("guarded-place-snapshot-mutated-slice-refused",
             encode([("app", 0)], [], [(0, neg_mut_slice)], 0, b"main", paths=["main.omg"])[0], 2),
            ("guarded-place-snapshot-inclusive-guard-refused",
             encode([("app", 0)], [], [(0, neg_inclusive)], 0, b"main", paths=["main.omg"])[0], 2),
            ("guarded-place-snapshot-unrelated-field-refused",
             encode([("app", 0)], [], [(0, neg_unrelated)], 0, b"main", paths=["main.omg"])[0], 2),
            ("joined-match-arm-exceeds-ceiling-refused",
             encode([("app", 0)], [], [(0, neg_joined_arm_hi)], 0, b"main", paths=["main.omg"])[0], 2),
            ("joined-match-fallback-unguarded-refused",
             encode([("app", 0)], [], [(0, neg_joined_fallback)], 0, b"main", paths=["main.omg"])[0], 2),
            ("joined-match-mutated-local-refused",
             encode([("app", 0)], [], [(0, neg_joined_mut)], 0, b"main", paths=["main.omg"])[0], 2),
            ("diff-ordered-zero-floor-rank-refused",
             encode([("app", 0)], [], [(0, neg_diff_zero)], 0, b"main", paths=["main.omg"])[0], 2),
            ("diff-ordered-fallback-arm-rank-refused",
             encode([("app", 0)], [], [(0, neg_diff_fallback)], 0, b"main", paths=["main.omg"])[0], 2),
            ("literal-set-in-hull-not-member-refused",
             encode([("app", 0)], [], [(0, neg_lit_hull)], 0, b"main", paths=["main.omg"])[0], 2),
            ("literal-set-superset-forward-refused",
             encode([("app", 0)], [], [(0, neg_lit_superset)], 0, b"main", paths=["main.omg"])[0], 2),
            ("literal-set-mixed-params-refused",
             encode([("app", 0)], [], [(0, neg_lit_mixed)], 0, b"main", paths=["main.omg"])[0], 2),
            ("literal-set-joined-arm-not-member-refused",
             encode([("app", 0)], [], [(0, neg_lit_joined)], 0, b"main", paths=["main.omg"])[0], 2),
        ],
    )


def signed_negation_mul_quotient_guarded_litset_and_record_field_exit_cases():
    st_src = (ROOT / "source/foundation/source-text/source_text.omg").read_bytes()
    st_driver = b"""use source_text.omg as st;
public machine main() -> u8 {
    mutable text: [u8; 7] = [104u8, 105u8, 10u8, 97u8, 195u8, 169u8, 98u8];
    let pos1: |st|::SourcePosition = |st|::source_position_of(@text[0..7], 6u64);
    let pos0: |st|::SourcePosition = |st|::source_position_of(@text[0..7], 0u64);
    let eq_ok: bool = |st|::source_bytes_eq(
        "xxabc", |st|::SourceByteRange { start: 2u64, end: 5u64 },
        "abc!!", |st|::SourceByteRange { start: 0u64, end: 3u64 }
    );
    mutable sample: [u8; 3] = [97u8, 10u8, 1u8];
    let dlen: u64 = |st|::display_literal_bytes_len(@sample[0..3]);
    mutable buf: [u8; 16];
    let dr: |st|::DisplayLiteralResult = |st|::display_literal_bytes(@sample[0..3], @mutable buf[0..16]);
    match pos1.line == 2u64 && pos1.column == 3u64 &&
          pos0.line == 1u64 && pos0.column == 1u64 &&
          eq_ok && dlen == 9u64 && dr.ok && dr.out_len == 9u64 &&
          buf[0] == 34u8 && buf[1] == 97u8 && buf[2] == 92u8 && buf[3] == 110u8 &&
          buf[4] == 92u8 && buf[5] == 120u8 && buf[6] == 48u8 && buf[7] == 49u8 && buf[8] == 34u8 {
        true -> 42u8,
        _ -> 1u8
    }
}
"""
    pos_signed_neg = b"""machine neg_i64(v: i64) -> u64 {
    match v >= 0i64 {
        true -> v as u64,
        _ -> match v == -9223372036854775808i64 {
            true -> 9223372036854775808u64,
            _ -> (-v) as u64
        }
    }
}
machine neg_narrow(a: i8, b: i16, c: i32) -> i32 requires a >= -127i8 && b >= -32767i16 && c >= -2147483647i32 {
    let na: i8 = -a;
    let nb: i16 = -b;
    let nc: i32 = -c;
    match na == 127i8 && nb == 300i16 && nc == 1000i32 { true -> 42i32, _ -> 1i32 }
}
public machine main() -> u8 {
    let x: u64 = neg_i64(-42i64);
    let y: u64 = neg_i64(-9223372036854775808i64);
    let z: i32 = neg_narrow(-127i8, -300i16, -1000i32);
    match x == 42u64 && y == 9223372036854775808u64 && z == 42i32 { true -> 42u8, _ -> 1u8 }
}
"""
    pos_guarded_litset = b"""machine use_radix(r: u8) -> u8 requires r == 2u8 || r == 8u8 || r == 10u8 || r == 16u8 { r }
machine check_radix(r: u8) -> u8 {
    let valid: bool = r == 2u8 || r == 8u8 || r == 10u8 || r == 16u8;
    match !valid {
        true -> 0u8,
        _ -> use_radix(r)
    }
}
public machine main() -> u8 {
    match check_radix(16u8) == 16u8 && check_radix(7u8) == 0u8 { true -> 42u8, _ -> 1u8 }
}
"""
    pos_mul_quotient = b"""machine mul_checked(mag: u64, base: u64) -> u64 requires base >= 2u64 {
    let max_mul: u64 = 18446744073709551615u64 / base;
    match mag <= max_mul {
        true -> mag * base,
        _ -> 0u64
    }
}
machine mul_u32(a: u32, b: u32) -> u32 requires b >= 1u32 {
    match a <= 4294967295u32 / b {
        true -> a * b,
        _ -> 0u32
    }
}
public machine main() -> u8 {
    match mul_checked(6u64, 7u64) == 42u64 && mul_u32(6u32, 7u32) == 42u32 { true -> 42u8, _ -> 1u8 }
}
"""

    def neg_case(name, code, needle):
        pkt, _, _, rows = encode([("app", 1)], [], [(0, code)], 0, b"main", paths=["main.omg"])
        return (name, pkt, (2, rows[0][1] + code.index(needle)))

    neg_cases = [
        neg_case(
            "signed-neg-unguarded-i64-refused",
            b"machine bad(v: i64) -> i64 { -v }\npublic machine main() -> u8 { let r: i64 = bad(1i64); match r == 0i64 { true -> 1u8, _ -> 42u8 } }\n",
            b"-v",
        ),
        neg_case(
            "signed-neg-unguarded-i8-refused",
            b"machine bad(v: i8) -> i8 { -v }\npublic machine main() -> u8 { let r: i8 = bad(1i8); match r == 0i8 { true -> 1u8, _ -> 42u8 } }\n",
            b"-v",
        ),
        neg_case(
            "signed-neg-cast-positive-refused",
            b"machine bad(v: i64) -> u64 requires v > 0i64 { (-v) as u64 }\npublic machine main() -> u8 { let r: u64 = bad(1i64); match r == 0u64 { true -> 1u8, _ -> 42u8 } }\n",
            b"(-v) as u64",
        ),
        neg_case(
            "signed-neg-mutated-i64-refused",
            b"machine bad(x: i64) -> i64 {\n    mutable v: i64 = x;\n    transition v != -9223372036854775808i64 {\n        true -> { v = -9223372036854775808i64; -v },\n        _ -> 0i64\n    }\n}\npublic machine main() -> u8 { let r: i64 = bad(1i64); match r == 0i64 { true -> 1u8, _ -> 42u8 } }\n",
            b"-v",
        ),
        neg_case(
            "guarded-litset-wrong-member-refused",
            b"machine use_radix(r: u8) -> u8 requires r == 2u8 || r == 8u8 || r == 10u8 || r == 16u8 { r }\nmachine check_radix(r: u8) -> u8 {\n    let valid: bool = r == 2u8 || r == 12u8 || r == 16u8;\n    match !valid {\n        true -> 0u8,\n        _ -> use_radix(r)\n    }\n}\npublic machine main() -> u8 { check_radix(12u8) }\n",
            b"use_radix(r)",
        ),
        neg_case(
            "guarded-litset-inequality-refused",
            b"machine use_radix(r: u8) -> u8 requires r == 2u8 || r == 8u8 || r == 10u8 || r == 16u8 { r }\nmachine check_radix(r: u8) -> u8 {\n    match r <= 16u8 {\n        true -> use_radix(r),\n        _ -> 0u8\n    }\n}\npublic machine main() -> u8 { check_radix(5u8) }\n",
            b"use_radix(r)",
        ),
        neg_case(
            "mul-quotient-fallback-arm-refused",
            b"machine bad(mag: u64, base: u64) -> u64 requires base >= 2u64 {\n    let max_mul: u64 = 18446744073709551615u64 / base;\n    match mag <= max_mul {\n        true -> 0u64,\n        _ -> mag * base\n    }\n}\npublic machine main() -> u8 { let r: u64 = bad(1u64, 2u64); match r == 0u64 { true -> 1u8, _ -> 42u8 } }\n",
            b"* base",
        ),
        neg_case(
            "mul-quotient-wrong-divisor-refused",
            b"machine bad(mag: u64, base: u64, other: u64) -> u64 requires base >= 2u64 && other >= 2u64 {\n    match mag <= 18446744073709551615u64 / other {\n        true -> mag * base,\n        _ -> 0u64\n    }\n}\npublic machine main() -> u8 { let r: u64 = bad(1u64, 10u64, 2u64); match r == 0u64 { true -> 1u8, _ -> 42u8 } }\n",
            b"* base",
        ),
        neg_case(
            "mul-quotient-mutated-base-refused",
            b"machine bad(mag: u64, b0: u64) -> u64 requires b0 >= 2u64 {\n    mutable base: u64 = b0;\n    transition base >= 2u64 {\n        true -> {\n            let max_mul: u64 = 18446744073709551615u64 / base;\n            base = 100u64;\n            match mag <= max_mul {\n                true -> mag * base,\n                _ -> 0u64\n            }\n        },\n        _ -> 0u64\n    }\n}\npublic machine main() -> u8 { let r: u64 = bad(1u64, 2u64); match r == 0u64 { true -> 1u8, _ -> 42u8 } }\n",
            b"* base",
        ),
        neg_case(
            "record-field-exit-bad-arm-refused",
            b"data Pair [copy] { a: u64; b: u64; }\nmachine bad(limit: u64, flag: bool) -> Pair\n    requires limit < 100u64\n    ensures result.a <= limit\n{\n    match flag {\n        true -> Pair { a: limit, b: 0u64 },\n        _ -> Pair { a: limit + 1u64, b: 0u64 }\n    }\n}\npublic machine main() -> u8 { let p: Pair = bad(5u64, true); match p.a == 5u64 { true -> 42u8, _ -> 1u8 } }\n",
            b"ensures result.a <= limit",
        ),
        neg_case(
            "record-field-exit-strict-from-weak-refused",
            b"data Res [copy] { out_len: u64; }\nmachine weak(buf: @mutable [u8], off: u64) -> Res\n    requires off <= buf.length\n    ensures result.out_len <= buf.length\n{ Res { out_len: off } }\nmachine bad(buf: @mutable [u8], off: u64) -> Res\n    requires off <= buf.length\n    ensures result.out_len < buf.length\n{ weak(buf, off) }\npublic machine main() -> u8 { mutable b: [u8; 4]; let r: Res = bad(@mutable b[0..4], 0u64); match r.out_len == 0u64 { true -> 42u8, _ -> 1u8 } }\n",
            b"ensures result.out_len < buf.length",
        ),
        neg_case(
            "record-field-exit-wrong-slice-refused",
            b"data Res [copy] { out_len: u64; }\nmachine helper(buf: @mutable [u8], off: u64) -> Res\n    requires off <= buf.length\n    ensures result.out_len <= buf.length\n{ Res { out_len: off } }\nmachine bad(a: @mutable [u8], b: @mutable [u8], off: u64) -> Res\n    requires off <= b.length\n    ensures result.out_len <= a.length\n{ helper(b, off) }\npublic machine main() -> u8 { mutable x: [u8; 2]; mutable y: [u8; 8]; let r: Res = bad(@mutable x[0..2], @mutable y[0..8], 0u64); match r.out_len == 0u64 { true -> 42u8, _ -> 1u8 } }\n",
            b"ensures result.out_len <= a.length",
        ),
        neg_case(
            "record-field-exit-mutated-local-refused",
            b"data Pair [copy] { a: u64; }\nmachine make(limit: u64) -> Pair ensures result.a <= limit { Pair { a: limit } }\nmachine need(x: u64, limit: u64) -> u64 requires x <= limit { x }\npublic machine main() -> u8 {\n    let lim: u64 = 10u64;\n    mutable p: Pair = make(lim);\n    p.a = 999u64;\n    let r: u64 = need(p.a, lim);\n    match r == 0u64 { true -> 1u8, _ -> 42u8 }\n}\n",
            b"need(p.a",
        ),
        neg_case(
            "diff-headroom-oob-index-refused",
            b"machine bad(buf: @mutable [u8], off: u64) -> u8 requires off <= buf.length {\n    transition buf.length >= 4u64 && off <= buf.length - 4u64 {\n        true -> { buf[off + 4u64] = 1u8; 1u8 },\n        _ -> 0u8\n    }\n}\npublic machine main() -> u8 { mutable b: [u8; 8]; bad(@mutable b[0..8], 0u64) }\n",
            b"buf[off + 4u64]",
        ),
        neg_case(
            "diff-headroom-overflow-add-refused",
            b"machine bad(buf: @mutable [u8], off: u64) -> u64 requires off <= buf.length {\n    transition buf.length >= 4u64 && off <= buf.length - 4u64 {\n        true -> off + 5u64,\n        _ -> 0u64\n    }\n}\npublic machine main() -> u8 { mutable b: [u8; 8]; let r: u64 = bad(@mutable b[0..8], 0u64); match r == 0u64 { true -> 1u8, _ -> 42u8 } }\n",
            b"+ 5u64",
        ),
        neg_case(
            "diff-headroom-zero-subtrahend-refused",
            b"machine bad(buf: @mutable [u8], off: u64) -> u8 requires off <= buf.length {\n    transition off <= buf.length - 0u64 {\n        true -> buf[off],\n        _ -> 0u8\n    }\n}\npublic machine main() -> u8 { mutable b: [u8; 8]; bad(@mutable b[0..8], 0u64) }\n",
            b"buf[off]",
        ),
    ]

    return (
        [
            ("unmodified-source-text-live",
             encode([("app", 1)], [], [(0, st_driver), (0, st_src)], 0, b"main", paths=["main.omg", "source_text.omg"])[0], 42),
            ("signed-unary-negation-live",
             encode([("app", 1)], [], [(0, pos_signed_neg)], 0, b"main", paths=["main.omg"])[0], 42),
            ("guarded-literal-set-live",
             encode([("app", 1)], [], [(0, pos_guarded_litset)], 0, b"main", paths=["main.omg"])[0], 42),
            ("mul-quotient-guard-live",
             encode([("app", 1)], [], [(0, pos_mul_quotient)], 0, b"main", paths=["main.omg"])[0], 42),
        ],
        neg_cases,
    )


def disjunctive_sum_diff_readd_widened_litset_and_scalar_slice_exit_cases():
    policy_core = b"public domain<T> T::Wrapping;\npublic domain<T> T::Trapping;\n"
    nl_src = (ROOT / "source/subsystems/compiler/foundation/numeric-literals/numeric_literals.omg").read_bytes()
    arith_src = (ROOT / "source/subsystems/compiler/foundation/numerics/arithmetic.omg").read_bytes()
    ic_src = (ROOT / "source/subsystems/compiler/foundation/numerics/integer_carrier.omg").read_bytes()
    cb_src = (ROOT / "source/foundation/wire/codec_bytes.omg").read_bytes()
    nl_driver = b"""use {wire}/codec_bytes.omg as cb;
use numerics/arithmetic.omg as arith;
use numerics/integer_carrier.omg as ic;
use numeric_literals.omg as nl;

public machine main() -> u8 terminates? {
    let a_mode: u8 = |arith|::arith_from_name("Wrapping");
    let fi_u64: |ic|::OptFixedInteger = |ic|::fixed_int_from_decimal_spelling("u64");
    let fi_i128: |ic|::OptFixedInteger = |ic|::fixed_int_from_decimal_spelling("i128");
    mutable large: [u8; 64];
    let p_hex: |nl|::IntegerParseResult = |nl|::int_lit_from_parts(false, 16u8, "2a", @mutable large[0..64]);
    let p_neg: |nl|::IntegerParseResult = |nl|::int_lit_from_parts(true, 10u8, "42", @mutable large[0..64]);
    let v_neg: |nl|::IntegerLiteral = |nl|::int_lit_from_value(-42i64);
    let b_neg: |nl|::OptU64 = |nl|::int_lit_bits_u64(v_neg);
    mutable out: [u8; 64];
    let sp: |cb|::WriteResult = |nl|::int_lit_canonical_spelling(p_hex.literal, @mutable out[0..64]);
    let sp_ok: bool = sp.ok && sp.next_pos == 4u64 && out[0] == 48u8 && out[1] == 120u8 && out[2] == 50u8 && out[3] == 97u8;
    mutable fout: [u8; 64];
    let fl: |nl|::FloatParseResult = |nl|::float_lit_parse_normalize("3_1.4f64", @mutable fout[0..64]);
    mutable nout: [u8; 64];
    let nf: |cb|::WriteResult = |nl|::negated_float_spelling("3.14", @mutable nout[0..64]);
    match a_mode == |arith|::ARITH_WRAPPING &&
          fi_u64.some && fi_u64.carrier.width == 64u64 &&
          fi_i128.some && fi_i128.carrier.width == 128u64 &&
          p_hex.ok && p_hex.literal.magnitude == 42u64 &&
          p_neg.ok && p_neg.literal.negative && p_neg.literal.magnitude == 42u64 &&
          b_neg.some && b_neg.value == 18446744073709551574u64 &&
          sp_ok &&
          fl.ok && fl.landing == |nl|::FLOAT_FMT_F64 && fl.text_len == 4u64 &&
          nf.ok && nf.next_pos == 5u64 && nout[0] == 45u8 {
        true -> 42u8,
        _ -> 1u8
    }
}
"""
    nl_pkt = encode(
        [("omega", 0), ("wire", 0), ("app", 1)],
        [(1, 0, "omega"), (2, 0, "omega"), (2, 1, "wire")],
        [(0, policy_core), (1, cb_src), (2, arith_src), (2, ic_src), (2, nl_src), (2, nl_driver)],
        5,
        b"main",
        paths=[
            "numeric/numeric_policy.omg",
            "codec_bytes.omg",
            "numerics/arithmetic.omg",
            "numerics/integer_carrier.omg",
            "numeric_literals.omg",
            "main.omg",
        ],
    )[0]

    def neg_case(name, code, needle):
        pkt, _, _, rows = encode([("app", 1)], [], [(0, code)], 0, b"main", paths=["main.omg"])
        return (name, pkt, (2, rows[0][1] + code.index(needle)))

    neg_cases = [
        neg_case(
            "disjunctive-sum-overflow-branch2-refused",
            b"machine bad(acc: u64, d: u64) -> u64 requires d <= 9u64 {\n    match acc <= 1844674407370955160u64 || (acc == 1844674407370955161u64 && d <= 6u64) {\n        true -> acc * 10u64 + d,\n        _ -> 0u64\n    }\n}\npublic machine main() -> u8 { let r: u64 = bad(1u64, 1u64); match r == 11u64 { true -> 42u8, _ -> 1u8 } }\n",
            b"+ d",
        ),
        neg_case(
            "disjunctive-sum-overflow-branch1-refused",
            b"machine bad(acc: u64, d: u64) -> u64 requires d <= 9u64 {\n    match acc <= 1844674407370955161u64 || (acc == 0u64 && d <= 5u64) {\n        true -> acc * 10u64 + d,\n        _ -> 0u64\n    }\n}\npublic machine main() -> u8 { let r: u64 = bad(1u64, 1u64); match r == 11u64 { true -> 42u8, _ -> 1u8 } }\n",
            b"+ d",
        ),
        neg_case(
            "diff-readd-too-large-refused",
            b"machine bad(v: i64) -> u64 {\n    match v < 0i64 && v != -9223372036854775808i64 {\n        true -> {\n            let mag: u64 = (-v) as u64;\n            (18446744073709551615u64 - mag) + 2u64\n        },\n        _ -> 0u64\n    }\n}\npublic machine main() -> u8 { let r: u64 = bad(-1i64); match r == 0u64 { true -> 42u8, _ -> 1u8 } }\n",
            b"+ 2u64",
        ),
        neg_case(
            "diff-readd-zero-mag-refused",
            b"machine bad(v: i64) -> u64 {\n    match v <= 0i64 && v != -9223372036854775808i64 {\n        true -> {\n            let mag: u64 = (-v) as u64;\n            (18446744073709551615u64 - mag) + 1u64\n        },\n        _ -> 0u64\n    }\n}\npublic machine main() -> u8 { let r: u64 = bad(0i64); match r == 0u64 { true -> 42u8, _ -> 1u8 } }\n",
            b"+ 1u64",
        ),
        neg_case(
            "widened-litset-wrong-member-refused",
            b"machine need(b: u64) -> u64 requires b == 2u64 || b == 8u64 || b == 10u64 || b == 16u64 { b }\nmachine bad(r: u8) -> u64 {\n    match r == 2u8 || r == 12u8 {\n        true -> need(r as u64),\n        _ -> 0u64\n    }\n}\npublic machine main() -> u8 { let r: u64 = bad(2u8); match r == 2u64 { true -> 42u8, _ -> 1u8 } }\n",
            b"need(r as u64)",
        ),
        neg_case(
            "mutable-record-field-mutated-litset-refused",
            b"data Box [copy] { r: u8; }\nmachine need(b: u64) -> u64 requires b == 2u64 || b == 8u64 || b == 10u64 || b == 16u64 { b }\nmachine touch(b: @mutable Box) { b.r = 7u8; }\npublic machine main() -> u8 {\n    mutable bx: Box = Box { r: 10u8 };\n    transition bx.r == 2u8 || bx.r == 8u8 || bx.r == 10u8 || bx.r == 16u8 {\n        true -> {\n            touch(@mutable bx);\n            let k: u64 = need(bx.r as u64);\n            match k == 10u64 { true -> 42u8, _ -> 1u8 }\n        },\n        _ -> 1u8\n    }\n}\n",
            b"need(bx.r as u64)",
        ),
        neg_case(
            "dynamic-subrange-strict-zero-refused",
            b"machine need_nonempty(s: @[u8], i: u64) -> u8 requires i < s.length { s[i] }\nmachine bad(src: @[u8], n: u64) -> u8 requires n <= src.length {\n    need_nonempty(@src[..n], 0u64)\n}\npublic machine main() -> u8 { bad(\"abc\", 0u64) }\n",
            b"need_nonempty(@src[..n], 0u64)",
        ),
        neg_case(
            "dynamic-subrange-nonzero-index-refused",
            b"machine need_le(s: @[u8], i: u64) -> u64 requires i <= s.length { i }\nmachine bad(src: @[u8], n: u64) -> u64 requires n <= src.length {\n    need_le(@src[..n], 1u64)\n}\npublic machine main() -> u8 { let r: u64 = bad(\"abc\", 0u64); match r == 1u64 { true -> 42u8, _ -> 1u8 } }\n",
            b"need_le(@src[..n], 1u64)",
        ),
        neg_case(
            "scalar-slice-exit-strict-from-weak-refused",
            b"machine weak(s: @[u8], end: u64) -> u64 requires end <= s.length ensures result <= s.length { end }\nmachine bad(s: @[u8], end: u64) -> u64 requires end <= s.length ensures result < s.length { weak(s, end) }\npublic machine main() -> u8 { let r: u64 = bad(\"abc\", 3u64); match r == 3u64 { true -> 42u8, _ -> 1u8 } }\n",
            b"ensures result < s.length",
        ),
        neg_case(
            "scalar-slice-exit-wrong-slice-refused",
            b"machine helper(s: @[u8], end: u64) -> u64 requires end <= s.length ensures result <= s.length { end }\nmachine bad(a: @[u8], b: @[u8], end: u64) -> u64 requires end <= b.length ensures result <= a.length { helper(b, end) }\npublic machine main() -> u8 { let r: u64 = bad(\"a\", \"abcd\", 4u64); match r == 4u64 { true -> 42u8, _ -> 1u8 } }\n",
            b"ensures result <= a.length",
        ),
        neg_case(
            "slice-len-snapshot-oob-refused",
            b"machine bad(s: @[u8]) -> u8 {\n    let n: u64 = s.length;\n    s[n]\n}\npublic machine main() -> u8 { bad(\"abc\") }\n",
            b"s[n]",
        ),
    ]

    return (
        [("unmodified-numeric-literals-and-numerics-live", nl_pkt, 42)],
        neg_cases,
    )


def nested_transitions_linear_ranking_and_nonzero_entry_cases():
    bp_src = (ROOT / "source/subsystems/compiler/foundation/language-core/intrinsics/byte_predicates.omg").read_bytes()
    bp_driver = b"""
use byte_predicates.omg as bp;

public machine main() -> u8 reaches none {
    let hello: [u8; 5] = [104u8, 101u8, 108u8, 108u8, 111u8];
    let with_nul: [u8; 3] = [97u8, 0u8, 98u8];
    let empty: [u8; 1] = [0u8];
    let ok_ascii: bool = |bp|::pred_holds_for(|bp|::PRED_VALID_UTF8, @hello[0..5]) &&
        |bp|::pred_holds_for(|bp|::PRED_ASCII_ONLY, @hello[0..5]) &&
        |bp|::pred_holds_for(|bp|::PRED_NO_NUL, @hello[0..5]) &&
        !|bp|::pred_holds_for(|bp|::PRED_NO_NUL, @with_nul[0..3]) &&
        |bp|::pred_holds_for(|bp|::PRED_NON_EMPTY, @hello[0..5]) &&
        !|bp|::pred_holds_for(|bp|::PRED_NON_EMPTY, @empty[0..0]);
    let utf8_2: [u8; 2] = [0xC3u8, 0xA9u8];
    let utf8_3: [u8; 3] = [0xE2u8, 0x82u8, 0xACu8];
    let utf8_4: [u8; 4] = [0xF0u8, 0x9Fu8, 0x98u8, 0x80u8];
    let bad_overlong: [u8; 2] = [0xC0u8, 0xAFu8];
    let bad_surr: [u8; 3] = [0xEDu8, 0xA0u8, 0x80u8];
    let bad_trunc: [u8; 2] = [0xE2u8, 0x82u8];
    let ok_u: bool = |bp|::pred_is_valid_utf8(@utf8_2[0..2]) &&
        |bp|::pred_is_valid_utf8(@utf8_3[0..3]) &&
        |bp|::pred_is_valid_utf8(@utf8_4[0..4]) &&
        !|bp|::pred_is_valid_utf8(@bad_overlong[0..2]) &&
        !|bp|::pred_is_valid_utf8(@bad_surr[0..3]) &&
        !|bp|::pred_is_valid_utf8(@bad_trunc[0..2]);
    let ok_meta: bool = |bp|::pred_is_concat_preserving(|bp|::PRED_VALID_UTF8) &&
        |bp|::pred_is_subslice_preserving(|bp|::PRED_NO_NUL) &&
        |bp|::pred_implies(|bp|::PRED_ASCII_ONLY, |bp|::PRED_VALID_UTF8) &&
        |bp|::pred_in_mask(|bp|::pred_mask_bit(|bp|::PRED_NO_NUL), |bp|::PRED_NO_NUL);
    transition ok_ascii && ok_u && ok_meta { true -> 42u8, _ -> 1u8 }
}
"""
    bp_pkt = encode(
        [("app", 0)],
        [],
        [(0, bp_src), (0, bp_driver)],
        1,
        b"main",
        paths=["byte_predicates.omg", "main.omg"],
    )[0]

    pos_linear_src = b"""
data Tag [copy] { case A; case B; }

machine nonzero_left(x: u64) -> u64 requires x != 0u64 reaches none { x - 1u64 }
machine nonzero_right(x: u64) -> u64 requires 0u64 != x reaches none { x - 1u64 }

machine trim_sum(n: u64) -> u64
    requires n <= 16u64
    reaches none
    terminates by n + n + 1
{
    transition n == 0u64 { true -> 0u64, _ -> check_top(n) }
    machine check_top(k: u64) -> u64
        requires k >= 1u64, k <= 16u64
        reaches none
        terminates by k + k
    {
        transition k == 3u64 { true -> k, _ -> trim_sum(k - 1u64) }
    }
}

machine walk3(n: u64) -> u64
    requires n <= 16u64
    reaches none
    terminates by n + n + n
{
    transition n == 0u64 { true -> 10u64, _ -> step(n - 1u64) }
    machine step(idx: u64) -> u64
        requires idx < 16u64
        reaches none
        terminates by idx + idx + idx + 2
    {
        cmp2(idx)
    }
    machine cmp2(idx: u64) -> u64
        requires idx < 16u64
        reaches none
        terminates by idx + idx + idx + 1
    {
        walk3(idx)
    }
}

machine diff_scaled(i: u64, lim: u64) -> u64
    requires i <= lim, lim <= 16u64
    reaches none
    terminates by 2 * (lim - i) + 1
{
    transition i == lim { true -> i, _ -> diff_body(i, lim) }
    machine diff_body(i: u64, lim: u64) -> u64
        requires i < lim, lim <= 16u64
        reaches none
        terminates by 2 * (lim - i)
    {
        diff_scaled(i + 1u64, lim)
    }
}

machine u8_tight(n: u8) -> u8
    requires n <= 127u8
    reaches none
    terminates by 2 * n + 1
{
    transition n == 0u8 { true -> 7u8, _ -> u8_tight(n - 1u8) }
}

machine nested_dispatch(x: u8, t: Tag) -> u8 reaches none {
    transition x > 0u8 {
        true -> {
            let y: u8 = x - 1u8;
            transition y {
                0u8 -> 10u8,
                1u8 -> {
                    transition t {
                        Tag::A -> 20u8,
                        Tag::B -> 30u8
                    }
                },
                _ -> 40u8
            }
        },
        _ -> 0u8
    }
}

public machine main() -> u8 reaches none {
    let nz1: u64 = nonzero_left(5u64);
    let nz2: u64 = nonzero_right(4u64);
    let a: u64 = trim_sum(5u64);
    let b: u64 = walk3(4u64);
    let c: u64 = diff_scaled(1u64, 5u64);
    let d: u8 = u8_tight(10u8);
    let e: u8 = nested_dispatch(2u8, Tag::B);
    transition (nz1 == 4u64) && (nz2 == 3u64) && (a == 3u64) && (b == 10u64) && (c == 5u64) && (d == 7u8) && (e == 30u8) {
        true -> 42u8,
        _ -> 1u8
    }
}
"""
    pos_linear_pkt = encode([("app", 0)], [], [(0, pos_linear_src)], 0, b"main", paths=["main.omg"])[0]

    def neg_case(name, code, status, needle):
        pkt, _, _, rows = encode([("app", 0)], [], [(0, code)], 0, b"main", paths=["main.omg"])
        return (name, pkt, (status, rows[0][1] + code.index(needle)))

    neg_cases = [
        neg_case(
            "nested-pred-transition-missing-default-refused",
            b"public machine main() -> u8 reaches none {\n    let x: u8 = 5u8;\n    transition x > 0u8 {\n        true -> {\n            transition {\n                x == 1u8 -> 1u8,\n                x == 2u8 -> 2u8\n            }\n        },\n        _ -> 0u8\n    }\n}\n",
            2,
            b"-> 1u8",
        ),
        neg_case(
            "nested-bool-transition-nonexhaustive-refused",
            b"public machine main() -> u8 reaches none {\n    let x: u8 = 5u8;\n    transition x > 0u8 {\n        true -> {\n            transition x == 1u8 {\n                true -> 1u8\n            }\n        },\n        _ -> 0u8\n    }\n}\n",
            1,
            b"-> 1u8",
        ),
        neg_case(
            "nested-int-transition-nonexhaustive-refused",
            b"public machine main() -> u8 reaches none {\n    let x: u8 = 5u8;\n    transition x > 0u8 {\n        true -> {\n            transition x {\n                1u8 -> 1u8,\n                2u8 -> 2u8\n            }\n        },\n        _ -> 0u8\n    }\n}\n",
            1,
            b"-> 1u8",
        ),
        neg_case(
            "chained-zero-step-slice-rank-refused",
            b"machine loop_bad(bytes: @[u8], idx: u64) -> bool\n    requires idx <= bytes.length\n    reaches none\n    terminates by bytes.length - idx\n{\n    transition idx >= bytes.length {\n        true -> true,\n        _ -> {\n            let i1: u64 = idx + 0u64;\n            let i2: u64 = i1 + 0u64;\n            transition i2 <= bytes.length {\n                true -> loop_bad(bytes, i2),\n                _ -> false\n            }\n        }\n    }\n}\npublic machine main() -> u8 reaches none {\n    transition loop_bad(\"a\", 0u64) { true -> 42u8, _ -> 1u8 }\n}\n",
            2,
            b"loop_bad(bytes, i2)",
        ),
        neg_case(
            "linear-rank-unbounded-u64-refused",
            b"machine bad(n: u64) -> u64\n    reaches none\n    terminates by n + n + 1\n{\n    transition n == 0u64 { true -> 0u64, _ -> bad(n - 1u64) }\n}\npublic machine main() -> u8 reaches none {\n    transition bad(1u64) == 0u64 { true -> 42u8, _ -> 1u8 }\n}\n",
            1,
            b"machine bad",
        ),
        neg_case(
            "linear-rank-u8-overflow-128-refused",
            b"machine bad(n: u8) -> u8\n    requires n <= 128u8\n    reaches none\n    terminates by 2 * n + 1\n{\n    transition n == 0u8 { true -> 0u8, _ -> bad(n - 1u8) }\n}\npublic machine main() -> u8 reaches none {\n    transition bad(1u8) == 0u8 { true -> 42u8, _ -> 1u8 }\n}\n",
            1,
            b"machine bad",
        ),
        neg_case(
            "linear-rank-diff-unbounded-lim-refused",
            b"machine bad(i: u64, lim: u64) -> u64\n    requires i <= lim\n    reaches none\n    terminates by 2 * (lim - i) + 1\n{\n    transition i == lim { true -> 0u64, _ -> bad(i + 1u64, lim) }\n}\npublic machine main() -> u8 reaches none {\n    transition bad(0u64, 1u64) == 0u64 { true -> 42u8, _ -> 1u8 }\n}\n",
            1,
            b"machine bad",
        ),
        neg_case(
            "linear-rank-const-u8-overflow-refused",
            b"machine bad(g: u8) -> u8\n    requires g <= 100u8\n    reaches none\n    terminates by 3 * (100 - g) + 2\n{\n    transition g == 100u8 { true -> 0u8, _ -> bad(g + 1u8) }\n}\npublic machine main() -> u8 reaches none {\n    transition bad(100u8) == 0u8 { true -> 42u8, _ -> 1u8 }\n}\n",
            1,
            b"machine bad",
        ),
        neg_case(
            "linear-rank-nondecreasing-mutual-refused",
            b"machine a(n: u64) -> u64\n    requires n <= 16u64\n    reaches none\n    terminates by n + n + 1\n{\n    transition n == 0u64 { true -> 0u64, _ -> b(n) }\n    machine b(k: u64) -> u64\n        requires k <= 16u64\n        reaches none\n        terminates by k + k\n    {\n        a(k)\n    }\n}\npublic machine main() -> u8 reaches none {\n    transition a(1u64) == 0u64 { true -> 42u8, _ -> 1u8 }\n}\n",
            2,
            b"a(k)",
        ),
        neg_case(
            "linear-rank-overshoot-offset-refused",
            b"machine a(n: u64) -> u64\n    requires n <= 16u64\n    reaches none\n    terminates by n + n\n{\n    transition n == 0u64 { true -> 0u64, _ -> b(n - 1u64) }\n    machine b(k: u64) -> u64\n        requires k <= 16u64\n        reaches none\n        terminates by k + k + 3\n    {\n        a(k)\n    }\n}\npublic machine main() -> u8 reaches none {\n    transition a(1u64) == 0u64 { true -> 42u8, _ -> 1u8 }\n}\n",
            2,
            b"b(n - 1u64)",
        ),
        neg_case(
            "nonzero-entry-zero-call-refused",
            b"machine nz(x: u64) -> u64 requires x != 0u64 reaches none { x - 1u64 }\npublic machine main() -> u8 reaches none {\n    transition nz(0u64) == 0u64 { true -> 42u8, _ -> 1u8 }\n}\n",
            2,
            b"nz(0u64)",
        ),
    ]

    return (
        [
            ("unmodified-byte-predicates-live", bp_pkt, 42),
            ("linear-ranking-nested-transitions-and-nonzero-entry", pos_linear_pkt, 42),
        ],
        neg_cases,
    )


def word_shrink_call_arm_match_and_record_slice_cases():
    pos_src = rb"""
data Box [copy] { v: u64; }
data Span [copy] { start: u64; len: u64; }
data Tag [copy] { v: u8; }

machine gcd(a: u64, b: u64) -> u64 {
    step(a, b)
    machine step(x: u64, y: u64) -> u64 terminates by y {
        transition y == 0 { true -> x, _ -> step(y, x % y) }
    }
}

machine count_div(n: u64) -> u64 {
    step(n, 0)
    machine step(x: u64, acc: u64) -> u64 requires acc <= 100 terminates by x {
        transition x == 0 || acc == 100 { true -> acc, _ -> step(x / 2, acc + 1) }
    }
}

machine count_shr(n: u64) -> u64 {
    step(n, 0)
    machine step(x: u64, acc: u64) -> u64 requires acc <= 100 terminates by x {
        transition x == 0 || acc == 100 { true -> acc, _ -> step(x >> 1, acc + 1) }
    }
}

machine bump(b: @mutable Box, x: u64) -> u64 requires x < 16 ensures result <= 16 {
    b.v = x + 1;
    x + 1
}

machine match_call_arm(flag: bool, x: u64) -> u16 requires x < 16 {
    mutable b: Box = Box { v: 0 };
    let out: u64 = match flag {
        true -> bump(@mutable b, x),
        _ -> x
    };
    out as u16
}

machine helper(s: @[u8], start: u64, len: u64, tag: Tag) -> u64
    requires start <= s.length && len <= s.length - start
{
    step(s, start, start + len, tag)
    machine step(s: @[u8], pos: u64, end: u64, tag: Tag) -> u64
        requires pos <= end && end <= s.length
    {
        transition pos < end {
            true -> (s[pos] as u64) + (tag.v as u64),
            _ -> tag.v as u64
        }
    }
}

machine mk_tag() -> Tag { Tag { v: 10 } }

machine use_span(s: @[u8], sp: Span) -> u64
    requires sp.start <= s.length && sp.len <= s.length - sp.start
{
    helper(s, sp.start, sp.len, mk_tag())
}

machine make_span() -> Span { Span { start: 1, len: 2 } }

machine check_span(s: @[u8], sp: Span) -> u64 {
    transition sp.start <= s.length && sp.len <= s.length - sp.start {
        true -> use_span(s, sp),
        _ -> 0
    }
}

machine main() -> u8 {
    let g: u64 = gcd(48, 18);
    let cd: u64 = count_div(16);
    let cs: u64 = count_shr(16);
    let m1: u16 = match_call_arm(true, 10);
    let m2: u16 = match_call_arm(false, 10);
    let buf: [u8; 4] = [10, 32, 99, 0];
    let sp: Span = make_span();
    let sv: u64 = check_span(@buf[0..4], sp);
    transition (g == 6) && (cd == 5) && (cs == 5) && (m1 == 11u16) && (m2 == 10u16) && (sv == 42) {
        true -> 42,
        _ -> 1
    }
}
"""
    pos_pkt = encode([("app", 0)], [], [(0, pos_src)], 0, b"main", paths=["main.omg"])[0]

    def neg_case(name, code, status, needle):
        pkt, _, _, rows = encode([("app", 0)], [], [(0, code)], 0, b"main", paths=["main.omg"])
        return (name, pkt, (status, rows[0][1] + code.index(needle)))

    neg_cases = [
        neg_case(
            "mod-rank-wrong-divisor-refused",
            b"machine bad_gcd(a: u64, b: u64, c: u64) -> u64 requires c >= 1 {\n    step(a, b, c)\n    machine step(x: u64, y: u64, z: u64) -> u64 requires z >= 1 terminates by y {\n        transition y == 0 { true -> x, _ -> step(y, x % z, z) }\n    }\n}\nmachine main() -> u8 { transition bad_gcd(48, 18, 100) == 6 { true -> 42, _ -> 1 } }\n",
            2,
            b"step(y, x % z, z)",
        ),
        neg_case(
            "div-rank-zero-possible-refused",
            b"machine bad_div0(n: u64) -> u64 {\n    step(n)\n    machine step(x: u64) -> u64 terminates by x {\n        step(x / 2)\n    }\n}\nmachine main() -> u8 { transition bad_div0(0) == 0 { true -> 42, _ -> 1 } }\n",
            2,
            b"step(x / 2)",
        ),
        neg_case(
            "div-rank-by-one-refused",
            b"machine bad_div1(n: u64) -> u64 {\n    step(n)\n    machine step(x: u64) -> u64 terminates by x {\n        transition x == 0 { true -> 0, _ -> step(x / 1) }\n    }\n}\nmachine main() -> u8 { transition bad_div1(5) == 0 { true -> 42, _ -> 1 } }\n",
            2,
            b"step(x / 1)",
        ),
        neg_case(
            "shr-rank-zero-possible-refused",
            b"machine bad_shr0(n: u64) -> u64 {\n    step(n)\n    machine step(x: u64) -> u64 terminates by x {\n        step(x >> 1)\n    }\n}\nmachine main() -> u8 { transition bad_shr0(0) == 0 { true -> 42, _ -> 1 } }\n",
            2,
            b"step(x >> 1)",
        ),
        neg_case(
            "shr-rank-by-zero-refused",
            b"machine bad_shrk(n: u64) -> u64 {\n    step(n)\n    machine step(x: u64) -> u64 terminates by x {\n        transition x == 0 { true -> 0, _ -> step(x >> 0) }\n    }\n}\nmachine main() -> u8 { transition bad_shrk(5) == 0 { true -> 42, _ -> 1 } }\n",
            2,
            b"step(x >> 0)",
        ),
        neg_case(
            "match-call-arm-unbounded-refused",
            b"data Box [copy] { v: u64; }\nmachine bump(b: @mutable Box, x: u64) -> u64 requires x < 16 { b.v = x + 1; x + 1 }\nmachine use_it(flag: bool, x: u64) -> u16 requires x < 16 {\n    mutable b: Box = Box { v: 0 };\n    let out: u64 = match flag { true -> bump(@mutable b, x), _ -> x };\n    out as u16\n}\nmachine main() -> u8 { transition use_it(true, 10) == 11u16 { true -> 42, _ -> 1 } }\n",
            2,
            b"out as u16",
        ),
        neg_case(
            "owned-record-field-slice-unguarded-refused",
            b"data Span [copy] { start: u64; len: u64; }\nmachine use_span(s: @[u8], sp: Span) -> u64 requires sp.start <= s.length && sp.len <= s.length - sp.start { sp.start }\nmachine caller(s: @[u8], sp: Span) -> u64 { use_span(s, sp) }\nmachine main() -> u8 { let buf: [u8; 4] = [1, 2, 3, 4]; transition caller(@buf[0..4], Span { start: 0, len: 1 }) == 0 { true -> 42, _ -> 1 } }\n",
            2,
            b"use_span(s, sp)",
        ),
        neg_case(
            "owned-record-field-slice-mutable-refused",
            b"data Span [copy] { start: u64; len: u64; }\nmachine use_span(s: @[u8], sp: Span) -> u64 requires sp.start <= s.length && sp.len <= s.length - sp.start { sp.start }\nmachine caller(s: @[u8]) -> u64 {\n    mutable sp: Span = Span { start: 0, len: 1 };\n    transition sp.start <= s.length && sp.len <= s.length - sp.start {\n        true -> { sp.start = 999; use_span(s, sp) },\n        _ -> 0\n    }\n}\nmachine main() -> u8 { let buf: [u8; 4] = [1, 2, 3, 4]; transition caller(@buf[0..4]) == 0 { true -> 42, _ -> 1 } }\n",
            2,
            b"use_span(s, sp)",
        ),
        neg_case(
            "stable-slice-extent-mut-arg-refused",
            b"data Box [copy] { start: u64; }\nmachine helper(s: @[u8], start: u64, len: u64, tag: u64) -> u64 requires start <= s.length && len <= s.length - start { tag }\nmachine bump(b: @mutable Box) -> u64 { b.start = 999; 1 }\nmachine caller(s: @[u8]) -> u64 {\n    mutable b: Box = Box { start: 0 };\n    let len: u64 = 1;\n    transition b.start <= s.length && len <= s.length - b.start {\n        true -> helper(s, b.start, len, bump(@mutable b)),\n        _ -> 0\n    }\n}\nmachine main() -> u8 { let buf: [u8; 4] = [1, 2, 3, 4]; transition caller(@buf[0..4]) == 1 { true -> 42, _ -> 1 } }\n",
            2,
            b"helper(s, b.start, len, bump(@mutable b))",
        ),
    ]

    return (
        [("word-shrink-ranking-call-arm-match-and-record-slice-bounds", pos_pkt, 42)],
        neg_cases,
    )


def diff_floor_stmt_arm_upper_lower_exit_alias_and_incl_ne_cases():
    pos_src = rb"""
data Res [copy] { ok: bool; val: u64; }

machine step18(pos: u64, end: u64) -> u64 requires pos <= end terminates by end - pos {
    transition pos < end {
        true -> {
            let rem: u64 = end - pos;
            transition rem > 18 {
                true -> step18(pos + 18, end),
                _ -> pos
            }
        },
        _ -> pos
    }
}

machine read_chunk(text: @[u8], pos: u64, chunk_end: u64, val: u64, scale: u64) -> Res
    requires pos <= chunk_end && chunk_end <= text.length
    requires val < 1000000000000000000u64
    requires scale <= 1000000000000000000u64
    terminates by chunk_end - pos
{
    transition pos < chunk_end {
        true -> {
            let b: u8 = text[pos];
            match b >= 48u8 && b <= 57u8 {
                true -> {
                    let d: u64 = (b - 48u8) as u64;
                    match scale <= 100000000000000000u64 && val < 100000000000000000u64 {
                        true -> read_chunk(text, pos + 1, chunk_end, val * 10 + d, scale * 10),
                        _ -> Res { ok: false, val: 0 }
                    }
                },
                _ -> Res { ok: false, val: 0 }
            }
        },
        _ -> Res { ok: true, val: val }
    }
}

machine find_exp(text: @[u8], i: u64) -> u64
    requires i <= text.length
    ensures result >= i && result <= text.length
    terminates by text.length - i
{
    transition i < text.length {
        true -> match text[i] == 101u8 { true -> i, _ -> find_exp(text, i + 1) },
        _ -> text.length
    }
}

machine find_dot(text: @[u8], i: u64, limit: u64) -> u64
    requires limit <= text.length && i <= limit
    ensures result >= i && result <= limit
    terminates by limit - i
{
    transition i < limit {
        true -> match text[i] == 46u8 { true -> i, _ -> find_dot(text, i + 1, limit) },
        _ -> limit
    }
}

machine need_range(s: @[u8], a: u64, len: u64) -> u64
    requires a <= s.length && len <= s.length - a
{
    len
}

machine next_pos(text: @[u8], pos: u64) -> u64 requires pos <= text.length {
    transition pos == text.length {
        true -> pos,
        _ -> pos + 1
    }
}

machine parse_all(text: @[u8]) -> bool requires text.length >= 1 {
    let b0: u8 = text[0];
    let start: u64 = match b0 == 45u8 || b0 == 43u8 { true -> 1, _ -> 0 };
    let exp_pos: u64 = find_exp(text, start);
    let mant_end: u64 = exp_pos;
    let dot_pos: u64 = find_dot(text, start, mant_end);
    let whole_start: u64 = start;
    let whole_len: u64 = dot_pos - start;
    let frac_start: u64 = match dot_pos < mant_end { true -> dot_pos + 1, _ -> mant_end };
    let frac_len: u64 = mant_end - frac_start;
    (need_range(text, whole_start, whole_len) == 2) &&
        (need_range(text, frac_start, frac_len) == 1) &&
        (next_pos(text, exp_pos) == 6)
}

machine main() -> u8 {
    let s18: u64 = step18(0, 40);
    let digs: [u8; 2] = [52, 50];
    let rc: Res = read_chunk(@digs[0..2], 0, 2, 0, 1);
    let txt: [u8; 6] = [43, 49, 50, 46, 53, 101];
    let ok: bool = parse_all(@txt[0..6]);
    transition (s18 == 36) && rc.ok && (rc.val == 42) && ok {
        true -> 42,
        _ -> 1
    }
}
"""
    pos_pkt = encode([("app", 0)], [], [(0, pos_src)], 0, b"main", paths=["main.omg"])[0]

    def neg_case(name, code, status, needle):
        pkt, _, _, rows = encode([("app", 0)], [], [(0, code)], 0, b"main", paths=["main.omg"])
        return (name, pkt, (status, rows[0][1] + code.index(needle)))

    neg_cases = [
        neg_case(
            "diff-floor-insufficient-strict-refused",
            b"machine target(a: u64, b: u64) -> u64 requires a < b { a }\nmachine bad(pos: u64, end: u64) -> u64 requires pos <= end {\n    let rem: u64 = end - pos;\n    transition rem >= 18 { true -> target(pos + 18, end), _ -> 0 }\n}\nmachine main() -> u8 { transition bad(0, 40) == 18 { true -> 42, _ -> 1 } }\n",
            2,
            b"target(pos + 18, end)",
        ),
        neg_case(
            "diff-floor-mutable-rem-refused",
            b"machine target(a: u64, b: u64) -> u64 requires a <= b { a }\nmachine bad(pos: u64, end: u64) -> u64 requires pos <= end {\n    mutable rem: u64 = end - pos;\n    rem = 100;\n    transition rem > 18 { true -> target(pos + 18, end), _ -> 0 }\n}\nmachine main() -> u8 { transition bad(0, 10) == 0 { true -> 42, _ -> 1 } }\n",
            2,
            b"+ 18",
        ),
        neg_case(
            "stmt-arm-word-upper-mutable-local-refused",
            b"machine need(v: u64) -> u64 requires v < 1000000000000000000u64 { v }\nmachine bad(x: u8, val: u64) -> u64 {\n    mutable b: u8 = x;\n    match b >= 48u8 && b <= 57u8 {\n        true -> { b = 200u8; let d: u64 = (b - 48u8) as u64; match val < 100000000000000000u64 { true -> need(val * 10 + d), _ -> 0 } },\n        _ -> 0\n    }\n}\nmachine main() -> u8 { transition bad(48u8, 0) == 0 { true -> 42, _ -> 1 } }\n",
            2,
            b"- 48u8",
        ),
        neg_case(
            "result-param-lower-unproved-exit-refused",
            b"machine bad_lower(i: u64) -> u64 ensures result >= i { 0 }\nmachine main() -> u8 { transition bad_lower(5) == 0 { true -> 42, _ -> 1 } }\n",
            2,
            b"ensures result >= i",
        ),
        neg_case(
            "result-param-lower-strict-from-incl-refused",
            b"machine id_ge(i: u64) -> u64 ensures result >= i { i }\nmachine need_gt(a: u64, b: u64) -> u64 requires a < b { a }\nmachine bad(i: u64) -> u64 { let r: u64 = id_ge(i); need_gt(i, r) }\nmachine main() -> u8 { transition bad(5) == 5 { true -> 42, _ -> 1 } }\n",
            2,
            b"need_gt(i, r)",
        ),
        neg_case(
            "result-param-upper-unproved-slice-refused",
            b"machine id_le(limit: u64) -> u64 ensures result <= limit { limit }\nmachine need_len(s: @[u8], x: u64) -> u64 requires x <= s.length { x }\nmachine bad(s: @[u8], limit: u64) -> u64 { let r: u64 = id_le(limit); need_len(s, r) }\nmachine main() -> u8 { let buf: [u8; 2] = [1, 2]; transition bad(@buf[0..2], 10) == 10 { true -> 42, _ -> 1 } }\n",
            2,
            b"need_len(s, r)",
        ),
        neg_case(
            "immutable-alias-mutable-copy-refused",
            b"machine need(s: @[u8], a: u64, len: u64) -> u64 requires a <= s.length && len <= s.length - a { len }\nmachine test(s: @[u8], flag: bool) -> u64 requires s.length >= 2 {\n    let start: u64 = match flag { true -> 1, _ -> 0 };\n    mutable whole_start: u64 = start;\n    whole_start = 2;\n    let whole_len: u64 = s.length - start;\n    need(s, whole_start, whole_len)\n}\nmachine main() -> u8 { let buf: [u8; 3] = [1, 2, 3]; transition test(@buf[0..3], true) == 2 { true -> 42, _ -> 1 } }\n",
            2,
            b"need(s, whole_start, whole_len)",
        ),
        neg_case(
            "immutable-alias-separate-calls-refused",
            b"machine need(s: @[u8], a: u64, len: u64) -> u64 requires a <= s.length && len <= s.length - a { len }\nmachine pick() -> u64 ensures result <= 1 { 1 }\nmachine test(s: @[u8]) -> u64 requires s.length >= 2 {\n    let a: u64 = pick();\n    let b: u64 = pick();\n    let len: u64 = s.length - a;\n    need(s, b, len)\n}\nmachine main() -> u8 { let buf: [u8; 3] = [1, 2, 3]; transition test(@buf[0..3]) == 2 { true -> 42, _ -> 1 } }\n",
            2,
            b"need(s, b, len)",
        ),
        neg_case(
            "incl-order-ne-unguarded-plus-one-refused",
            b"machine bad(text: @[u8], pos: u64) -> u64 requires pos <= text.length { pos + 1 }\nmachine main() -> u8 { let s: [u8; 3] = [1, 2, 3]; transition bad(@s[0..3], 1) == 2 { true -> 42, _ -> 1 } }\n",
            2,
            b"+ 1",
        ),
    ]

    return (
        [("diff-floor-stmt-arm-upper-lower-exit-alias-and-incl-ne", pos_pkt, 42)],
        neg_cases,
    )


def signed_cast_diff_rank_composite_extent_and_sub_ceiling_cases():
    pos_src = b"""machine u32_from_i32_bits(v: i32) -> u32 {
    match v >= 0i32 {
        true -> v as u32,
        _ -> ((v + 2147483647i32 + 1i32) as u32) + 2147483648u32
    }
}

machine i32_from_u32_bits(raw: u32) -> i32 {
    match raw < 2147483648u32 {
        true -> raw as i32,
        _ -> ((raw - 2147483648u32) as i32) - 2147483647i32 - 1i32
    }
}

machine narrow_signed_casts(a: i16, b: i8, c: i32) -> u64 {
    let x: u16 = match a >= 0i16 { true -> a as u16, _ -> 0u16 };
    let y: u8 = match b >= 0i8 { true -> b as u8, _ -> 0u8 };
    let z: u64 = match c >= 0i32 { true -> c as u64, _ -> 0u64 };
    let w: u16 = match c >= 0i32 && c <= 65535i32 { true -> c as u16, _ -> 0u16 };
    (x as u64) + (y as u64) + z + (w as u64)
}

machine next_step(idx: u64, end: u64) -> u64
    requires idx <= end
{
    match end - idx >= 2u64 {
        true -> idx + 2u64,
        _ -> end
    }
}

machine scan_param_diff(idx: u64, end: u64, acc: u64) -> u64
    requires idx <= end && acc <= 100u64
    terminates by end - idx
{
    transition idx < end {
        true -> {
            let nxt: u64 = next_step(idx, end);
            transition nxt <= end && acc < 100u64 {
                true -> {
                    transition end - nxt < end - idx {
                        true -> scan_param_diff(nxt, end, acc + 1u64),
                        _ -> acc
                    }
                },
                _ -> acc
            }
        },
        _ -> acc
    }
}

machine scan_const_diff(idx: u64, acc: u64) -> u64
    requires idx <= 10u64 && acc <= 100u64
    terminates by 10u64 - idx
{
    transition idx < 10u64 {
        true -> {
            let nxt: u64 = next_step(idx, 10u64);
            transition nxt <= 10u64 && acc < 100u64 {
                true -> {
                    transition 10u64 - nxt < 10u64 - idx {
                        true -> scan_const_diff(nxt, acc + 1u64),
                        _ -> acc
                    }
                },
                _ -> acc
            }
        },
        _ -> acc
    }
}

machine scan_slice_diff(s: @[u8], idx: u64, acc: u64) -> u64
    requires idx <= s.length && acc <= 100u64
    terminates by s.length - idx
{
    transition idx < s.length {
        true -> {
            let nxt: u64 = next_step(idx, s.length);
            transition nxt <= s.length && acc < 100u64 {
                true -> {
                    transition s.length - nxt < s.length - idx {
                        true -> scan_slice_diff(s, nxt, acc + 1u64),
                        _ -> acc
                    }
                },
                _ -> acc
            }
        },
        _ -> acc
    }
}

machine copy_range(src: @[u8], sb: u64, cnt: u64, dst: @mutable [u8], db: u64, i: u64)
    requires i <= cnt
    requires sb <= src.length && cnt <= src.length - sb
    requires db <= dst.length && cnt <= dst.length - db
    terminates by cnt - i
{
    transition i < cnt {
        true -> {
            dst[db + i] = src[sb + i];
            copy_range(src, sb, cnt, dst, db, i + 1u64)
        },
        _ -> {}
    }
}

machine write_subrange(src: @[u8], start: u64, end: u64, dst: @mutable [u8], wo: u64) -> u64 {
    match start <= end && end <= src.length && wo <= dst.length && (end - start) <= dst.length - wo {
        true -> {
            let count: u64 = end - start;
            copy_range(src, start, count, dst, wo, 0u64);
            wo + count
        },
        _ -> wo
    }
}

machine sub_ceiling_check(start_len: u64, span_count: u64, wide_x: u64, wide_y: u64) -> u64 {
    let a: u64 = match start_len <= 64u64 && span_count <= 64u64 - start_len {
        true -> 64u64 - span_count,
        _ -> 0u64
    };
    let b: u32 = match wide_y <= 4294967295u64 && wide_x <= 4294967295u64 - wide_y {
        true -> wide_x as u32,
        _ -> 0u32
    };
    a + (b as u64)
}

machine main() -> u8 {
    let r1: i32 = i32_from_u32_bits(u32_from_i32_bits(-1i32));
    let r2: i32 = i32_from_u32_bits(u32_from_i32_bits(123456789i32));
    let r3: i32 = i32_from_u32_bits(u32_from_i32_bits(-2147483647i32 - 1i32));
    let nc: u64 = narrow_signed_casts(3i16, 4i8, 5i32);
    let p_steps: u64 = scan_param_diff(0u64, 5u64, 0u64);
    let c_steps: u64 = scan_const_diff(0u64, 0u64);
    let src: [u8; 4] = [10u8, 20u8, 30u8, 40u8];
    let s_steps: u64 = scan_slice_diff(@src[..], 0u64, 0u64);
    mutable dst: [u8; 4] = [0u8, 0u8, 0u8, 0u8];
    let nw: u64 = write_subrange(@src[..], 1u64, 3u64, @mutable dst[..], 1u64);
    let sc: u64 = sub_ceiling_check(10u64, 24u64, 7u64, 100u64);
    transition (r1 == -1i32) && (r2 == 123456789i32) && (r3 == -2147483647i32 - 1i32) &&
        (nc == 17u64) && (p_steps == 3u64) && (c_steps == 5u64) && (s_steps == 2u64) &&
        (nw == 3u64) && (dst[1] == 20u8) && (dst[2] == 30u8) && (sc == 47u64) {
        true -> 42,
        _ -> 1
    }
}
"""
    pos_pkt = encode([("app", 0)], [], [(0, pos_src)], 0, b"main", paths=["main.omg"])[0]

    def neg_case(name, code, status, needle):
        pkt, _, _, rows = encode([("app", 0)], [], [(0, code)], 0, b"main", paths=["main.omg"])
        return (name, pkt, (status, rows[0][1] + code.index(needle)))

    neg_cases = [
        neg_case(
            "i32-to-u32-unguarded-negative-refused",
            b"machine bad(v: i32) -> u32 { v as u32 }\nmachine main() -> u8 { transition bad(1i32) == 1u32 { true -> 42, _ -> 1 } }\n",
            2,
            b"v as u32",
        ),
        neg_case(
            "i32-to-u16-overflow-refused",
            b"machine bad(v: i32) -> u16 { match v >= 0i32 { true -> v as u16, _ -> 0u16 } }\nmachine main() -> u8 { transition bad(1i32) == 1u16 { true -> 42, _ -> 1 } }\n",
            2,
            b"v as u16",
        ),
        neg_case(
            "i32-add-wide-unproved-ceiling-refused",
            b"machine bad(v: i32) -> i32 { match v <= 0i32 { true -> (v + 2147483647i32) + 1i32, _ -> 0i32 } }\nmachine main() -> u8 { transition bad(-1i32) == 2147483647i32 { true -> 42, _ -> 1 } }\n",
            2,
            b"+ 1i32",
        ),
        neg_case(
            "diff-rank-non-strict-le-refused",
            b"machine bad(idx: u64, end: u64) -> u64 requires idx <= end terminates by end - idx {\n    transition idx < end {\n        true -> {\n            transition end - idx <= end - idx { true -> bad(idx, end), _ -> 0u64 }\n        },\n        _ -> 0u64\n    }\n}\nmachine main() -> u8 { transition bad(0u64, 2u64) == 0u64 { true -> 42, _ -> 1 } }\n",
            2,
            b"bad(idx, end)",
        ),
        neg_case(
            "diff-rank-mutable-next-refused",
            b"machine bad(idx: u64, end: u64) -> u64 requires idx <= end terminates by end - idx {\n    transition idx < end {\n        true -> {\n            mutable nxt: u64 = end;\n            transition nxt <= end {\n                true -> {\n                    transition end - nxt < end - idx {\n                        true -> { nxt = idx; transition nxt <= end { true -> bad(nxt, end), _ -> 0u64 } },\n                        _ -> 0u64\n                    }\n                },\n                _ -> 0u64\n            }\n        },\n        _ -> 0u64\n    }\n}\nmachine main() -> u8 { transition bad(0u64, 2u64) == 0u64 { true -> 42, _ -> 1 } }\n",
            2,
            b"bad(nxt, end)",
        ),
        neg_case(
            "diff-rank-wrong-arg-refused",
            b"machine bad(idx: u64, end: u64) -> u64 requires idx <= end terminates by end - idx {\n    transition idx < end {\n        true -> {\n            let nxt: u64 = end;\n            transition nxt <= end {\n                true -> {\n                    transition end - nxt < end - idx { true -> bad(idx, end), _ -> 0u64 }\n                },\n                _ -> 0u64\n            }\n        },\n        _ -> 0u64\n    }\n}\nmachine main() -> u8 { transition bad(0u64, 2u64) == 0u64 { true -> 42, _ -> 1 } }\n",
            2,
            b"bad(idx, end)",
        ),
        neg_case(
            "composite-extent-mutable-end-refused",
            b"machine need(dst: @mutable [u8], wo: u64, cnt: u64) -> u64 requires wo <= dst.length && cnt <= dst.length - wo { cnt }\nmachine bad(start: u64, e: u64, dst: @mutable [u8], wo: u64) -> u64 requires start <= 1000u64 {\n    mutable end: u64 = e;\n    match start <= end && wo <= dst.length && (end - start) <= dst.length - wo {\n        true -> {\n            end = start + 100u64;\n            match start <= end {\n                true -> { let count: u64 = end - start; need(dst, wo, count) },\n                _ -> 0u64\n            }\n        },\n        _ -> 0u64\n    }\n}\nmachine main() -> u8 { mutable b: [u8; 2] = [0u8, 0u8]; transition bad(0u64, 1u64, @mutable b[..], 0u64) == 1u64 { true -> 42, _ -> 1 } }\n",
            2,
            b"need(dst, wo, count)",
        ),
        neg_case(
            "sub-ceiling-from-addition-refused",
            b"machine bad(x: u64, y: u64) -> u64 requires y <= 10u64 {\n    match x <= 64u64 + y { true -> 64u64 - x, _ -> 0u64 }\n}\nmachine main() -> u8 { transition bad(10u64, 5u64) == 54u64 { true -> 42, _ -> 1 } }\n",
            2,
            b"- x",
        ),
    ]

    return (
        [("signed-cast-diff-rank-composite-extent-and-sub-ceiling", pos_pkt, 42)],
        neg_cases,
    )


def helper_rank_inherit_match_trans_and_slice_eq_cases():
    pos_src = b"""machine sum_with_helpers(limit: u64) -> u64
    requires limit <= 20u64
{
    loop_head(0u64, limit, 0u64)

    machine loop_head(i: u64, limit: u64, acc: u64) -> u64
        requires i <= limit && limit <= 20u64 && acc <= 100u64
        terminates by limit - i
    {
        transition i < limit && acc < 100u64 {
            true -> step_one(i, limit, acc),
            _ -> acc
        }
    }

    machine step_one(i: u64, limit: u64, acc: u64) -> u64
        requires i < limit && limit <= 20u64 && acc < 100u64
    {
        step_two(i, limit, acc + 1u64)
    }

    machine step_two(i: u64, limit: u64, acc: u64) -> u64
        requires i < limit && limit <= 20u64 && acc <= 100u64
    {
        loop_head(i + 1u64, limit, acc)
    }
}

machine bsearch_match_trans(pages: @[u64], low: u64, high: u64, slot: u64) -> u64
    requires low <= high && high <= pages.length
    terminates by high - low
{
    match low < high {
        true -> {
            let mid: u64 = low + ((high - low) / 2u64);
            match pages[mid] <= slot {
                true -> {
                    let next_low: u64 = mid + 1u64;
                    transition high - next_low < high - low {
                        true -> bsearch_match_trans(pages, next_low, high, slot),
                        _ -> next_low
                    }
                },
                false -> {
                    transition mid - low < high - low {
                        true -> bsearch_match_trans(pages, low, mid, slot),
                        _ -> mid
                    }
                }
            }
        },
        false -> low
    }
}

machine helper_scan(g: @[u32]) -> u8 { 0u8 }

machine check_eq_after_call(n: u64, s: @[bool]) -> u64
    requires n <= 64u64 && s.length == n
{
    n
}

machine validate_eq(n: u64, g: @[u32], s: @[bool], gen: u32) -> u64 {
    match gen == 0u32 || n > 64u64 {
        true -> 0u64,
        false -> match g.length != n || s.length != n {
            true -> 0u64,
            false -> {
                let scan: u8 = helper_scan(g);
                match scan == 2u8 {
                    true -> 0u64,
                    false -> check_eq_after_call(n, s)
                }
            }
        }
    }
}

machine main() -> u8 {
    let sh: u64 = sum_with_helpers(7u64);
    let arr: [u64; 4] = [10u64, 20u64, 30u64, 40u64];
    let idx: u64 = bsearch_match_trans(@arr[..], 0u64, 4u64, 25u64);
    let g: [u32; 3] = [1u32, 1u32, 1u32];
    let s: [bool; 3] = [true, false, true];
    let eqv: u64 = validate_eq(3u64, @g[..], @s[..], 1u32);
    transition (sh == 7u64) && (idx == 2u64) && (eqv == 3u64) {
        true -> 42,
        _ -> 1
    }
}
"""
    pos_pkt = encode([("app", 0)], [], [(0, pos_src)], 0, b"main", paths=["main.omg"])[0]

    def neg_case(name, code, status, needle):
        pkt, _, _, rows = encode([("app", 0)], [], [(0, code)], 0, b"main", paths=["main.omg"])
        return (name, pkt, (status, rows[0][1] + code.index(needle)))

    neg_cases = [
        neg_case(
            "helper-rank-inherit-non-decreasing-cycle-refused",
            b"machine outer(limit: u64) -> u64 {\n    head(0u64, limit)\n    machine head(i: u64, limit: u64) -> u64 requires i <= limit terminates by limit - i {\n        transition i < limit { true -> step(i, limit), _ -> i }\n    }\n    machine step(i: u64, limit: u64) -> u64 requires i < limit {\n        head(i, limit)\n    }\n}\nmachine main() -> u8 { transition outer(3u64) == 3u64 { true -> 42, _ -> 1 } }\n",
            2,
            b"step(i, limit)",
        ),
        neg_case(
            "helper-rank-inherit-unproved-entry-refused",
            b"machine outer(limit: u64) -> u64 {\n    head(0u64, limit)\n    machine head(i: u64, limit: u64) -> u64 requires i <= limit terminates by limit - i {\n        transition i < limit { true -> step(i, limit), _ -> i }\n    }\n    machine step(i: u64, limit: u64) -> u64 {\n        transition i < limit { true -> head(i + 1u64, limit), _ -> i }\n    }\n}\nmachine main() -> u8 { transition outer(3u64) == 3u64 { true -> 42, _ -> 1 } }\n",
            2,
            b"step(i, limit)",
        ),
        neg_case(
            "helper-rank-inherit-diverging-helper-refused",
            b"machine outer(limit: u64) -> u64 {\n    head(0u64, limit)\n    machine head(i: u64, limit: u64) -> u64 requires i <= limit terminates by limit - i {\n        transition i < limit { true -> step(i, limit), _ -> i }\n    }\n    machine step(i: u64, limit: u64) -> u64 requires i < limit terminates? {\n        head(i + 1u64, limit)\n    }\n}\nmachine main() -> u8 { transition outer(3u64) == 3u64 { true -> 42, _ -> 1 } }\n",
            2,
            b"step(i, limit)",
        ),
        neg_case(
            "match-arm-transition-non-tail-let-refused",
            b"machine bad(flag: bool) -> u64 {\n    let x: u64 = match flag {\n        true -> {\n            transition flag { true -> 1u64, _ -> 2u64 }\n        },\n        _ -> 0u64\n    };\n    x\n}\nmachine main() -> u8 { transition bad(true) == 1u64 { true -> 42, _ -> 1 } }\n",
            2,
            b"-> 1u64",
        ),
        neg_case(
            "match-arm-transition-non-exhaustive-refused",
            b"machine bad(flag: bool, x: u64) -> u64 {\n    match flag {\n        true -> {\n            transition x < 10u64 { true -> 1u64 }\n        },\n        _ -> 0u64\n    }\n}\nmachine main() -> u8 { transition bad(true, 1u64) == 1u64 { true -> 42, _ -> 1 } }\n",
            1,
            b"-> 1u64",
        ),
        neg_case(
            "slice-eq-enclosing-mutable-count-refused",
            b"machine helper(s: @[bool]) -> u8 { 0u8 }\nmachine need_eq(n: u64, s: @[bool]) -> u64 requires s.length == n { n }\nmachine bad(k: u64, s: @[bool]) -> u64 {\n    mutable n: u64 = k;\n    match s.length != n {\n        true -> 0u64,\n        false -> {\n            n = 99u64;\n            let t: u8 = helper(s);\n            match t == 0u8 { true -> need_eq(n, s), _ -> 0u64 }\n        }\n    }\n}\nmachine main() -> u8 { let s: [bool; 2] = [true, false]; transition bad(2u64, @s[..]) == 2u64 { true -> 42, _ -> 1 } }\n",
            2,
            b"need_eq(n, s)",
        ),
    ]

    return (
        [("helper-rank-inherit-match-trans-and-slice-eq", pos_pkt, 42)],
        neg_cases,
    )


def word_exit_value_order_field_sum_and_record_rank_cases():
    pos_src = b"""const U32_MAX_U64: u64 = 4294967295u64;

data PageRow [copy] {
    live: u64;
}

data SpanHead [copy] {
    a: u32;
    b: u32;
}

data SpanInfo [copy] {
    head: SpanHead;
    count: u32;
}

machine scan_capped(rows: @[PageRow], idx: u64, acc: u64) -> u64
    requires idx <= rows.length && acc <= U32_MAX_U64
    ensures result <= U32_MAX_U64
    terminates by rows.length - idx
{
    transition idx < rows.length {
        false -> acc,
        true -> {
            let r: PageRow = rows[idx];
            match r.live <= U32_MAX_U64 - acc {
                true -> scan_capped(rows, idx + 1u64, acc + r.live),
                false -> acc
            }
        }
    }
}

machine use_capped(rows: @[PageRow]) -> u64
    ensures result <= U32_MAX_U64
{
    scan_capped(rows, 0u64, 0u64)
}

machine has_slot(occ: @[bool], s: u64, e: u64) -> bool
    requires s <= e && e <= occ.length
{
    s < e
}

machine check_widened_order(n: u64, occ: @[bool], raw: u32) -> u8
    requires n <= 64u64 && occ.length == n
{
    match raw >= 1u32 && ((raw - 1u32) as u64) < n {
        false -> 1u8,
        true -> {
            let slot_index: u64 = (raw - 1u32) as u64;
            match has_slot(occ, 0u64, slot_index) || has_slot(occ, slot_index + 1u64, n) {
                true -> 42u8,
                false -> 2u8
            }
        }
    }
}

machine sum_rows_exact(rows: @[PageRow], idx: u64, acc: u64, expected: u64) -> bool
    requires idx <= rows.length && acc <= expected
    terminates by rows.length - idx
{
    match idx < rows.length {
        false -> acc == expected,
        true -> {
            let r: PageRow = rows[idx];
            match r.live <= expected - acc {
                false -> false,
                true -> sum_rows_exact(rows, idx + 1u64, acc + r.live, expected)
            }
        }
    }
}

machine count_span_by_val(span: SpanInfo, off: u32, acc: u32) -> u32
    requires off <= span.count && acc <= 100u32
    terminates by span.count - off
{
    transition off < span.count && acc < 100u32 {
        true -> count_span_by_val(span, off + 1u32, acc + 1u32),
        _ -> acc
    }
}

machine count_span_by_ref(span: @SpanInfo, off: u32, acc: u32) -> u32
    requires off <= span.count && acc <= 100u32
    terminates by span.count - off
{
    transition off < span.count && acc < 100u32 {
        true -> count_span_by_ref(span, off + 1u32, acc + 1u32),
        _ -> acc
    }
}

machine main() -> u8 {
    let rows: [PageRow; 3] = [PageRow { live: 10u64 }, PageRow { live: 20u64 }, PageRow { live: 12u64 }];
    let cap: u64 = use_capped(@rows[..]);
    let occ: [bool; 4] = [false, false, false, false];
    let ord: u8 = check_widened_order(4u64, @occ[..], 2u32);
    let exact: bool = sum_rows_exact(@rows[..], 0u64, 0u64, 42u64);
    let span: SpanInfo = SpanInfo { head: SpanHead { a: 1u32, b: 2u32 }, count: 5u32 };
    let v1: u32 = count_span_by_val(span, 0u32, 0u32);
    let v2: u32 = count_span_by_ref(@span, 0u32, 0u32);
    transition (cap == 42u64) && (ord == 42u8) && exact && (v1 == 5u32) && (v2 == 5u32) {
        true -> 42,
        _ -> 1
    }
}
"""
    pos_pkt = encode([("app", 0)], [], [(0, pos_src)], 0, b"main", paths=["main.omg"])[0]

    def neg_case(name, code, status, needle):
        pkt, _, _, rows = encode([("app", 0)], [], [(0, code)], 0, b"main", paths=["main.omg"])
        return (name, pkt, (status, rows[0][1] + code.index(needle)))

    neg_cases = [
        neg_case(
            "word-exit-ceiling-unproved-return-refused",
            b"const U32_MAX_U64: u64 = 4294967295u64;\nmachine bad(acc: u64) -> u64 requires acc <= U32_MAX_U64 ensures result <= U32_MAX_U64 { acc + 1u64 }\nmachine main() -> u8 { transition bad(1u64) == 2u64 { true -> 42, _ -> 1 } }\n",
            2,
            b"ensures result <= U32_MAX_U64",
        ),
        neg_case(
            "word-exit-ceiling-looser-callee-refused",
            b"const U32_MAX_U64: u64 = 4294967295u64;\nconst BIG_U64: u64 = 4294967296u64;\nmachine loose(acc: u64) -> u64 requires acc <= BIG_U64 ensures result <= BIG_U64 { acc }\nmachine bad(acc: u64) -> u64 requires acc <= BIG_U64 ensures result <= U32_MAX_U64 { loose(acc) }\nmachine main() -> u8 { transition bad(1u64) == 1u64 { true -> 42, _ -> 1 } }\n",
            2,
            b"ensures result <= U32_MAX_U64",
        ),
        neg_case(
            "value-order-inclusive-guard-plus-one-refused",
            b"machine need_le(a: u64, b: u64) -> u64 requires a <= b { a }\nmachine bad(n: u64, raw: u32) -> u64 requires n <= 64u64 {\n    match raw >= 1u32 && ((raw - 1u32) as u64) <= n {\n        false -> 0u64,\n        true -> {\n            let idx: u64 = (raw - 1u32) as u64;\n            need_le(idx + 1u64, n)\n        }\n    }\n}\nmachine main() -> u8 { transition bad(4u64, 2u32) == 2u64 { true -> 42, _ -> 1 } }\n",
            2,
            b"need_le(idx + 1u64, n)",
        ),
        neg_case(
            "value-order-mutable-bound-refused",
            b"machine need_le(a: u64, b: u64) -> u64 requires a <= b { a }\nmachine bad(k: u64, raw: u32) -> u64 requires k <= 64u64 {\n    mutable n: u64 = k;\n    match raw >= 1u32 && ((raw - 1u32) as u64) < n {\n        false -> 0u64,\n        true -> {\n            let idx: u64 = (raw - 1u32) as u64;\n            n = 0u64;\n            need_le(idx + 1u64, n)\n        }\n    }\n}\nmachine main() -> u8 { transition bad(4u64, 2u32) == 2u64 { true -> 42, _ -> 1 } }\n",
            2,
            b"need_le(idx + 1u64, n)",
        ),
        neg_case(
            "variable-sum-mutable-record-field-refused",
            b"data E [copy] { live: u64; }\nmachine need_le(a: u64, b: u64) -> u64 requires a <= b { a }\nmachine bad(acc: u64, exp: u64) -> u64 requires acc <= exp {\n    mutable e: E = E { live: 1u64 };\n    match e.live <= exp - acc {\n        false -> 0u64,\n        true -> {\n            e.live = 99u64;\n            need_le(acc + e.live, exp)\n        }\n    }\n}\nmachine main() -> u8 { transition bad(1u64, 10u64) == 2u64 { true -> 42, _ -> 1 } }\n",
            2,
            b"+ e.live",
        ),
        neg_case(
            "record-field-rank-missing-entry-bound-refused",
            b"data S [copy] { count: u32; }\nmachine bad(s: S, i: u32) terminates by s.count - i {\n    transition i < s.count { true -> bad(s, i + 1u32), _ -> {} }\n}\nmachine main() -> u8 { let s: S = S { count: 2u32 }; bad(s, 0u32); 42 }\n",
            1,
            b"machine bad(s: S, i: u32)",
        ),
        neg_case(
            "record-field-rank-non-decreasing-step-refused",
            b"data S [copy] { count: u32; }\nmachine bad(s: S, i: u32) requires i <= s.count terminates by s.count - i {\n    transition i < s.count { true -> bad(s, i), _ -> {} }\n}\nmachine main() -> u8 { let s: S = S { count: 2u32 }; bad(s, 0u32); 42 }\n",
            2,
            b"bad(s, i)",
        ),
        neg_case(
            "record-field-rank-different-record-arg-refused",
            b"data S [copy] { count: u32; }\nmachine bad(s: S, other: S, i: u32) requires i <= s.count && i < other.count terminates by s.count - i {\n    transition i < s.count { true -> bad(other, s, i + 1u32), _ -> {} }\n}\nmachine main() -> u8 { let s: S = S { count: 2u32 }; bad(s, s, 0u32); 42 }\n",
            2,
            b"bad(other, s, i + 1u32)",
        ),
    ]

    return (
        [("word-exit-value-order-field-sum-and-record-rank", pos_pkt, 42)],
        neg_cases,
    )


def slice_field_store_result_field_const_transfer_exit_and_scaled_order_cases():
    pos_src = b"""data Row [copy] {
    val: u64;
    live: bool;
}

data CarryOut [copy] {
    mask: u64;
    carry: u64;
}

data ScanPos [copy] {
    offset: u64;
    seen: bool;
}

machine retire_one(rows: @mutable [Row], idx: u64) {
    match idx < rows.length {
        true -> {
            rows[idx].live = false;
        },
        false -> {}
    }
}

machine make_carry(flag: bool) -> CarryOut
    ensures result.carry <= 1u64
{
    let c: u64 = match flag { true -> 1u64, _ -> 0u64 };
    CarryOut { mask: 7u64, carry: c }
}

machine wrap_carry(flag: bool, use_it: bool) -> CarryOut
    ensures result.carry <= 1u64
{
    let inner: CarryOut = match use_it {
        true -> make_carry(flag),
        _ -> CarryOut { mask: 0u64, carry: 0u64 }
    };
    CarryOut { mask: inner.mask, carry: inner.carry }
}

machine clamp_step(pos: u64, steps: u64, limit: u64) -> u64
    requires pos <= limit
    ensures result <= limit
    terminates by steps
{
    transition steps > 0u64 && pos < limit {
        true -> clamp_step(pos + 1u64, steps - 1u64, limit),
        _ -> pos
    }
}

machine scan_zeros(src: @[u8], offset: u64, seen: bool) -> ScanPos
    requires offset <= src.length
    ensures result.offset <= src.length
    terminates by src.length - offset
{
    transition offset < src.length {
        true -> {
            let b: u8 = src[offset];
            transition b == 48u8 {
                true -> scan_zeros(src, offset + 1u64, true),
                _ -> ScanPos { offset: offset, seen: seen }
            }
        },
        _ -> ScanPos { offset: offset, seen: seen }
    }
}

machine sum_words(words: @[u64], idx: u64, total: u64) -> u64
    requires idx <= words.length && words.length <= 16u64 && total <= idx * 64u64
    terminates by words.length - idx
{
    transition idx < words.length {
        true -> {
            let bits: u64 = words[idx];
            match bits <= 64u64 {
                true -> sum_words(words, idx + 1u64, total + bits),
                _ -> total
            }
        },
        _ -> total
    }
}

machine main() -> u8 {
    mutable rows: [Row; 2] = [Row { val: 10u64, live: true }, Row { val: 20u64, live: true }];
    retire_one(@mutable rows[..], 1u64);
    let c: CarryOut = wrap_carry(true, true);
    let cl: u64 = clamp_step(2u64, 5u64, 4u64);
    let src: [u8; 3] = [48u8, 48u8, 49u8];
    let sp: ScanPos = scan_zeros(@src[..], 0u64, false);
    let ws: [u64; 3] = [10u64, 20u64, 12u64];
    let tot: u64 = sum_words(@ws[..], 0u64, 0u64);
    transition rows[0u64].live && !rows[1u64].live && (c.carry == 1u64) && (cl == 4u64) && (sp.offset == 2u64) && sp.seen && (tot == 42u64) {
        true -> 42,
        _ -> 1
    }
}
"""
    pos_pkt = encode([("app", 0)], [], [(0, pos_src)], 0, b"main", paths=["main.omg"])[0]

    def neg_case(name, code, status, needle):
        pkt, _, _, rows = encode([("app", 0)], [], [(0, code)], 0, b"main", paths=["main.omg"])
        return (name, pkt, (status, rows[0][1] + code.index(needle)))

    neg_cases = [
        neg_case(
            "slice-field-store-shared-slice-refused",
            b"data Row [copy] { live: bool; }\nmachine bad(rows: @[Row], idx: u64) {\n    match idx < rows.length { true -> { rows[idx].live = false; }, false -> {} }\n}\nmachine main() -> u8 { let r: [Row; 1] = [Row { live: true }]; bad(@r[..], 0u64); 42 }\n",
            1,
            b"rows[idx].live = false",
        ),
        neg_case(
            "slice-field-store-unproved-index-refused",
            b"data Row [copy] { live: bool; }\nmachine bad(rows: @mutable [Row], idx: u64) {\n    rows[idx].live = false;\n}\nmachine main() -> u8 { mutable r: [Row; 1] = [Row { live: true }]; bad(@mutable r[..], 0u64); 42 }\n",
            2,
            b"rows[idx]",
        ),
        neg_case(
            "result-field-const-unproved-return-refused",
            b"data C [copy] { carry: u64; }\nmachine bad() -> C ensures result.carry <= 1u64 { C { carry: 2u64 } }\nmachine main() -> u8 { let c: C = bad(); transition c.carry == 2u64 { true -> 42, _ -> 1 } }\n",
            2,
            b"ensures result.carry <= 1u64",
        ),
        neg_case(
            "result-field-const-looser-callee-refused",
            b"data C [copy] { carry: u64; }\nmachine loose() -> C ensures result.carry <= 2u64 { C { carry: 2u64 } }\nmachine bad() -> C ensures result.carry <= 1u64 { let x: C = loose(); C { carry: x.carry } }\nmachine main() -> u8 { let c: C = bad(); transition c.carry == 2u64 { true -> 42, _ -> 1 } }\n",
            2,
            b"ensures result.carry <= 1u64",
        ),
        neg_case(
            "transfer-exit-param-not-bounded-refused",
            b"machine bad(pos: u64, steps: u64, lim: u64, other: u64) -> u64 requires pos <= lim && pos <= other ensures result <= lim terminates by steps {\n    transition steps > 0u64 { true -> bad(pos, steps - 1u64, other, other), _ -> pos }\n}\nmachine main() -> u8 { transition bad(1u64, 1u64, 2u64, 5u64) == 1u64 { true -> 42, _ -> 1 } }\n",
            2,
            b"ensures result <= lim",
        ),
        neg_case(
            "transfer-exit-field-different-slice-refused",
            b"data S [copy] { offset: u64; }\nmachine bad(a: @[u8], b: @[u8], off: u64) -> S requires off <= a.length && off <= b.length ensures result.offset <= a.length terminates by a.length - off {\n    transition off < a.length && off < b.length { true -> bad(b, a, off + 1u64), _ -> S { offset: off } }\n}\nmachine main() -> u8 { let x: [u8; 1] = [0u8]; let r: S = bad(@x[..], @x[..], 0u64); transition r.offset == 1u64 { true -> 42, _ -> 1 } }\n",
            2,
            b"ensures result.offset <= a.length",
        ),
        neg_case(
            "scaled-order-step-too-large-refused",
            b"machine bad(words: @[u64], idx: u64, total: u64) -> u64 requires idx <= words.length && words.length <= 16u64 && total <= idx * 64u64 terminates by words.length - idx {\n    transition idx < words.length {\n        true -> { let bits: u64 = words[idx]; match bits <= 65u64 { true -> bad(words, idx + 1u64, total + bits), _ -> total } },\n        _ -> total\n    }\n}\nmachine main() -> u8 { let w: [u64; 1] = [1u64]; transition bad(@w[..], 0u64, 0u64) == 1u64 { true -> 42, _ -> 1 } }\n",
            2,
            b"bad(words, idx + 1u64, total + bits)",
        ),
        neg_case(
            "scaled-order-unchanged-index-refused",
            b"machine bad(idx: u64, total: u64, steps: u64) -> u64 requires idx <= 16u64 && total <= idx * 64u64 terminates by steps {\n    transition steps > 0u64 { true -> bad(idx, total + 1u64, steps - 1u64), _ -> total }\n}\nmachine main() -> u8 { transition bad(0u64, 0u64, 1u64) == 1u64 { true -> 42, _ -> 1 } }\n",
            2,
            b"bad(idx, total + 1u64, steps - 1u64)",
        ),
    ]

    return (
        [("slice-field-store-result-field-const-transfer-exit-and-scaled-order", pos_pkt, 42)],
        neg_cases,
    )


def wildcard_match_guarded_chain_max_sub_slice_offset_split_sum_and_monotone_extent_cases():
    pos_src = rb"""
data Atom [copy] {
    tag: u8;
}

data Counter [copy] {
    n: u64;
}

machine bump_and_tag(counter: @mutable Counter) -> u8 {
    match counter.n < 100u64 {
        true -> {
            counter.n = counter.n + 1u64;
            1u8
        },
        _ -> 0u8
    }
}

machine wildcard_owner(counter: @mutable Counter) -> Atom {
    match bump_and_tag(counter) {
        _ -> Atom { tag: 7u8 }
    }
}

machine wildcard_ordinal(member: u8) -> u64 {
    match member {
        _ -> 11u64
    }
}

machine guarded_chain_prefix(text: @[u8], base: u8) -> u64 {
    match {
        base == 10u8 -> 0u64,
        text.length < 2u64 -> 99u64,
        text[0u64] != 48u8 -> 98u64,
        base == 16u8 && (text[1u64] == 120u8 || text[1u64] == 88u8) -> 2u64,
        _ -> 97u64
    }
}

machine sat_add_u64(a: u64, b: u64) -> u64 {
    let max_u64: u64 = 18446744073709551615u64;
    match b <= max_u64 - a {
        true -> a + b,
        _ -> max_u64
    }
}

machine complement_u8(a: u8) -> u8 {
    let max_u8: u8 = 255u8;
    max_u8 - a
}

machine has_suffix_ok(s: @[u8]) -> bool {
    transition s.length >= 6u64 {
        false -> false,
        true -> {
            let suffix_start: u64 = s.length - 6u64;
            s[suffix_start] == 124u8 && s[suffix_start + 1u64] == 58u8 && s[suffix_start + 5u64] == 116u8
        }
    }
}

machine pool_copy(src_off: u64, src_len: u64, out: @mutable [u8], dst_pos: u64) -> u64
    requires src_off <= 945u64 && src_len <= 945u64 - src_off && dst_pos <= out.length && src_len <= out.length - dst_pos
{
    dst_pos + src_len
}

machine nested_match_pool(src_off: u64, src_len: u64, out: @mutable [u8], dst_pos: u64) -> u64 {
    match src_off <= 945u64 && src_len <= 945u64 - src_off {
        true ->
            match dst_pos <= out.length && src_len <= out.length - dst_pos {
                true -> pool_copy(src_off, src_len, out, dst_pos),
                _ -> dst_pos
            },
        _ -> dst_pos
    }
}

machine split_target(low: u64, span: u64) -> u64
    requires low <= 100u64 && span <= 100u64 - low
{
    low + span
}

machine split_step(low: u64, span: u64) -> u64
    requires low <= 100u64 && span <= 100u64 - low
{
    transition span == 0u64 {
        true -> low,
        false -> {
            let rem: u64 = span - 1u64;
            let half: u64 = span / 2u64;
            transition half <= rem && half <= 100u64 - low {
                false -> low,
                true -> {
                    let mid: u64 = low + half;
                    transition mid >= 100u64 {
                        true -> low,
                        false -> split_target(mid + 1u64, rem - half)
                    }
                }
            }
        }
    }
}

machine walk_pair(a: @[u8], sa: u64, b: @[u8], sb: u64, len: u64) -> bool
    requires sa <= a.length && len <= a.length - sa && sb <= b.length && len <= b.length - sb
{
    len > 0u64
}

machine eq_spans(a: @[u8], sa: u64, la: u64, b: @[u8], sb: u64, lb: u64) -> bool {
    transition la == lb && sa <= a.length && la <= a.length - sa && sb <= b.length && lb <= b.length - sb {
        true -> walk_pair(a, sa, b, sb, la),
        _ -> false
    }
}

machine main() -> u8 {
    mutable c: Counter = Counter { n: 0u64 };
    let at: Atom = wildcard_owner(@mutable c);
    let ord: u64 = wildcard_ordinal(3u8);
    let hex: [u8; 3] = [48u8, 120u8, 65u8];
    let pfx: u64 = guarded_chain_prefix(@hex[..], 16u8);
    let s64a: u64 = sat_add_u64(18446744073709551610u64, 10u64);
    let s64b: u64 = sat_add_u64(10u64, 5u64);
    let c8: u8 = complement_u8(200u8);
    let suf: [u8; 7] = [65u8, 124u8, 58u8, 58u8, 78u8, 97u8, 116u8];
    let suf_ok: bool = has_suffix_ok(@suf[..]);
    mutable out: [u8; 8] = [0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8];
    let pos: u64 = nested_match_pool(10u64, 4u64, @mutable out[..], 2u64);
    let sp: u64 = split_step(10u64, 20u64);
    let eq_ok: bool = eq_spans(@hex[..], 1u64, 2u64, @suf[..], 2u64, 2u64);
    transition (c.n == 1u64) && (at.tag == 7u8) && (ord == 11u64) && (pfx == 2u64)
        && (s64a == 18446744073709551615u64) && (s64b == 15u64) && (c8 == 55u8)
        && suf_ok && (pos == 6u64) && (sp == 30u64) && eq_ok {
        true -> 42,
        _ -> 1
    }
}
"""
    pos_pkt = encode([("app", 0)], [], [(0, pos_src)], 0, b"main", paths=["main.omg"])[0]

    def neg_case(name, code, status, needle):
        pkt, _, _, rows = encode([("app", 0)], [], [(0, code)], 0, b"main", paths=["main.omg"])
        return (name, pkt, (status, rows[0][1] + code.index(needle)))

    neg_cases = [
        neg_case(
            "wildcard-only-match-wrong-return-type-refused",
            b"machine bad(x: u8) -> u64 { match x { _ -> true } }\nmachine main() -> u8 { let _r: u64 = bad(1u8); 42 }\n",
            1,
            b"true",
        ),
        neg_case(
            "guarded-chain-past-negated-length-refused",
            b"machine bad(text: @[u8]) -> bool {\n    match {\n        text.length < 2u64 -> false,\n        text[2u64] == 48u8 -> true,\n        _ -> false\n    }\n}\nmachine main() -> u8 { let b: [u8; 2] = [48u8, 49u8]; match bad(@b[..]) { true -> 42, _ -> 1 } }\n",
            2,
            b"text[2u64]",
        ),
        neg_case(
            "guarded-chain-weak-length-guard-refused",
            b"machine bad(text: @[u8]) -> bool {\n    match {\n        text.length < 1u64 -> false,\n        text[1u64] == 48u8 -> true,\n        _ -> false\n    }\n}\nmachine main() -> u8 { let b: [u8; 2] = [48u8, 49u8]; match bad(@b[..]) { true -> 42, _ -> 1 } }\n",
            2,
            b"text[1u64]",
        ),
        neg_case(
            "non-max-u64-subtraction-refused",
            b"machine bad(a: u64) -> u64 {\n    let almost_max: u64 = 18446744073709551614u64;\n    almost_max - a\n}\nmachine main() -> u8 { let _r: u64 = bad(1u64); 42 }\n",
            2,
            b"- a",
        ),
        neg_case(
            "slice-sub-offset-equal-subtrahend-refused",
            b"machine bad(s: @[u8]) -> bool {\n    transition s.length >= 6u64 {\n        false -> false,\n        true -> {\n            let start: u64 = s.length - 6u64;\n            s[start + 6u64] == 0u8\n        }\n    }\n}\nmachine main() -> u8 { let b: [u8; 6] = [0u8,0u8,0u8,0u8,0u8,0u8]; match bad(@b[..]) { true -> 42, _ -> 1 } }\n",
            2,
            b"s[start + 6u64]",
        ),
        neg_case(
            "slice-sub-offset-exceeds-subtrahend-refused",
            b"machine bad(s: @[u8]) -> bool {\n    transition s.length >= 6u64 {\n        false -> false,\n        true -> {\n            let start: u64 = s.length - 6u64;\n            s[start + 7u64] == 0u8\n        }\n    }\n}\nmachine main() -> u8 { let b: [u8; 6] = [0u8,0u8,0u8,0u8,0u8,0u8]; match bad(@b[..]) { true -> 42, _ -> 1 } }\n",
            2,
            b"+ 7u64",
        ),
        neg_case(
            "nested-match-sum-ceiling-too-loose-refused",
            b"machine callee(a: u64, b: u64) -> u64 requires a <= 945u64 && b <= 945u64 - a { a + b }\nmachine bad(a: u64, b: u64, flag: bool) -> u64 {\n    match a <= 946u64 && b <= 946u64 - a {\n        true -> match flag && a <= 945u64 { true -> callee(a, b), _ -> 0u64 },\n        _ -> 0u64\n    }\n}\nmachine main() -> u8 { let _r: u64 = bad(1u64, 1u64, true); 42 }\n",
            2,
            b"callee(a, b)",
        ),
        neg_case(
            "split-sum-conservation-extra-addend-refused",
            b"machine tgt(low: u64, span: u64) -> u64 requires low <= 100u64 && span <= 100u64 - low { low + span }\nmachine bad(low: u64, span: u64) -> u64 requires low <= 100u64 && span <= 100u64 - low {\n    transition span == 0u64 {\n        true -> low,\n        false -> {\n            let rem: u64 = span - 1u64;\n            let half: u64 = span / 2u64;\n            transition half <= rem && half <= 100u64 - low {\n                false -> low,\n                true -> {\n                    let mid: u64 = low + half;\n                    transition mid >= 99u64 { true -> low, false -> tgt(mid + 2u64, rem - half) }\n                }\n            }\n        }\n    }\n}\nmachine main() -> u8 { let _r: u64 = bad(0u64, 4u64); 42 }\n",
            2,
            b"tgt(mid + 2u64, rem - half)",
        ),
        neg_case(
            "monotone-slice-term-reversed-order-refused",
            b"machine walk(b: @[u8], sb: u64, len: u64) -> bool requires sb <= b.length && len <= b.length - sb { len > 0u64 }\nmachine bad(b: @[u8], sb: u64, la: u64, lb: u64) -> bool {\n    transition la >= lb && sb <= b.length && lb <= b.length - sb {\n        true -> walk(b, sb, la),\n        _ -> false\n    }\n}\nmachine main() -> u8 { let x: [u8; 4] = [0u8,0u8,0u8,0u8]; match bad(@x[..], 0u64, 1u64, 1u64) { true -> 42, _ -> 1 } }\n",
            2,
            b"walk(b, sb, la)",
        ),
        neg_case(
            "monotone-slice-term-unrelated-len-refused",
            b"machine walk(b: @[u8], sb: u64, len: u64) -> bool requires sb <= b.length && len <= b.length - sb { len > 0u64 }\nmachine bad(b: @[u8], sb: u64, la: u64, lb: u64) -> bool {\n    transition sb <= b.length && lb <= b.length - sb {\n        true -> walk(b, sb, la),\n        _ -> false\n    }\n}\nmachine main() -> u8 { let x: [u8; 4] = [0u8,0u8,0u8,0u8]; match bad(@x[..], 0u64, 1u64, 1u64) { true -> 42, _ -> 1 } }\n",
            2,
            b"walk(b, sb, la)",
        ),
    ]

    return (
        [("wildcard-match-guarded-chain-max-sub-slice-offset-split-sum-and-monotone-extent", pos_pkt, 42)],
        neg_cases,
    )


def nested_readonly_match_chained_rank_ne_slice_subrange_and_split_extent_cases():
    pos_src = rb"""
data Found [copy] {
    pos: u64;
}

machine bytes_eq_loop(a: @[u8], b: @[u8], i: u64) -> bool
    requires a.length == b.length && i <= a.length
    terminates by a.length - i
{
    transition i < a.length {
        true -> {
            transition a[i] == b[i] {
                true -> bytes_eq_loop(a, b, i + 1u64),
                _ -> false
            }
        },
        _ -> true
    }
}

machine bytes_eq(a: @[u8], b: @[u8]) -> bool {
    transition a.length == b.length {
        true -> bytes_eq_loop(a, b, 0u64),
        _ -> false
    }
}

machine nested_readonly_base(op: @[u8]) -> u64 {
    let base: u64 = match bytes_eq(op, "a") {
        true -> 40u64,
        _ ->
            match bytes_eq(op, "b") {
                true -> 48u64,
                _ -> 999u64
            }
    };
    base + 1u64
}

machine bsearch_const(arr: @[u8; 16], low: u64, span: u64, target: u8) -> u64
    requires low <= 16u64 && span <= 16u64 - low
    terminates by span
{
    transition span == 0u64 {
        true -> low,
        false -> {
            let rem: u64 = span - 1u64;
            let half: u64 = span / 2u64;
            transition half <= rem && half <= 16u64 - low {
                false -> low,
                true -> {
                    let mid: u64 = low + half;
                    transition mid >= 16u64 {
                        true -> low,
                        false -> {
                            transition arr[mid] < target {
                                true -> bsearch_const(arr, mid + 1u64, rem - half, target),
                                _ -> bsearch_const(arr, low, half, target)
                            }
                        }
                    }
                }
            }
        }
    }
}

machine bsearch_slice(s: @[u8], low: u64, span: u64, target: u8) -> Found
    requires low <= s.length && span <= s.length - low
    ensures result.pos <= s.length
    terminates by span
{
    match span == 0u64 {
        true -> Found { pos: low },
        false -> {
            let rem: u64 = span - 1u64;
            let half: u64 = span / 2u64;
            match half <= rem && half < s.length - low {
                true -> {
                    let mid: u64 = low + half;
                    transition s[mid] < target {
                        true -> bsearch_slice(s, mid + 1u64, rem - half, target),
                        _ -> bsearch_slice(s, low, half, target)
                    }
                },
                false -> Found { pos: low }
            }
        }
    }
}

machine check_width_start(text: @[u8], pos: u64) -> u8 {
    match pos < text.length {
        false -> 0u8,
        true -> {
            let width_start: u64 = pos + 1u64;
            match width_start == text.length {
                true -> 1u8,
                false -> text[width_start]
            }
        }
    }
}

machine copy_zero_base(src: @[u8], dst: @mutable [u8], base: u64, idx: u64)
    requires base <= dst.length && src.length <= dst.length - base && idx <= src.length
    terminates by src.length - idx
{
    transition idx >= src.length {
        true -> {},
        _ -> {
            dst[base + idx] = src[idx];
            copy_zero_base(src, dst, base, idx + 1u64)
        }
    }
}

machine write_joined(root: @[u8], field: @[u8], out: @mutable [u8]) -> u64 {
    transition root.length >= out.length {
        true -> 0u64,
        _ -> {
            let prefix: u64 = root.length + 1u64;
            let avail: u64 = out.length - prefix;
            transition field.length > avail {
                true -> 0u64,
                _ -> {
                    copy_zero_base(root, out, 0u64, 0u64);
                    out[root.length] = 46u8;
                    copy_zero_base(field, out, prefix, 0u64);
                    prefix + field.length
                }
            }
        }
    }
}

machine check_subrange_end(pos: u64, count: u64) -> u64
    requires pos <= count
{
    count - pos
}

machine main() -> u8 {
    let b1: u64 = nested_readonly_base("b");
    let arr: [u8; 16] = [1u8, 3u8, 5u8, 7u8, 9u8, 11u8, 13u8, 15u8, 17u8, 19u8, 21u8, 23u8, 25u8, 27u8, 29u8, 31u8];
    let idx1: u64 = bsearch_const(@arr, 0u64, 16u64, 13u8);
    let count: u64 = 10u64;
    let fnd: Found = bsearch_slice(@arr[0u64..count], 0u64, count, 11u8);
    let rem: u64 = check_subrange_end(fnd.pos, count);
    let w: u8 = check_width_start("u64", 0u64);
    mutable out: [u8; 8] = [0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8];
    let n: u64 = write_joined("ab", "cd", @mutable out[..]);
    transition (b1 == 49u64) && (idx1 == 6u64) && (fnd.pos == 5u64) && (rem == 5u64)
        && (w == 54u8) && (n == 5u64) && (out[2u64] == 46u8) && (out[4u64] == 100u8) {
        true -> 42,
        _ -> 1
    }
}
"""
    pos_pkt = encode([("app", 0)], [], [(0, pos_src)], 0, b"main", paths=["main.omg"])[0]

    def neg_case(name, code, status, needle):
        pkt, _, _, rows = encode([("app", 0)], [], [(0, code)], 0, b"main", paths=["main.omg"])
        return (name, pkt, (status, rows[0][1] + code.index(needle)))

    neg_cases = [
        neg_case(
            "nested-match-arm-unbounded-u64-add-refused",
            b"machine bad(flag: bool, x: u64) -> u64 {\n    let base: u64 = match flag { true -> 1u64, _ -> match flag { true -> 2u64, _ -> x } };\n    base + 1u64\n}\nmachine main() -> u8 { let _r: u64 = bad(false, 1u64); 42 }\n",
            2,
            b"+ 1u64",
        ),
        neg_case(
            "chained-rank-zero-first-sub-refused",
            b"machine bad(span: u64, d: u64) -> u64 terminates by span {\n    let rem: u64 = span - 0u64;\n    transition d <= rem {\n        true -> bad(rem - d, d),\n        _ -> span\n    }\n}\nmachine main() -> u8 { let _r: u64 = bad(1u64, 0u64); 42 }\n",
            2,
            b"bad(rem - d, d)",
        ),
        neg_case(
            "strict-slice-index-without-ne-refused",
            b"machine bad(text: @[u8], pos: u64) -> u8 {\n    match pos < text.length {\n        false -> 0u8,\n        true -> { let w: u64 = pos + 1u64; text[w] }\n    }\n}\nmachine main() -> u8 { let b: [u8; 2] = [1u8, 2u8]; bad(@b[..], 0u64) }\n",
            2,
            b"text[w]",
        ),
        neg_case(
            "strict-slice-index-ne-without-le-refused",
            b"machine bad(text: @[u8], w: u64) -> u8 {\n    match w == text.length {\n        true -> 0u8,\n        false -> text[w]\n    }\n}\nmachine main() -> u8 { let b: [u8; 2] = [1u8, 2u8]; bad(@b[..], 0u64) }\n",
            2,
            b"text[w]",
        ),
        neg_case(
            "slice-extent-zero-addend-unproved-order-refused",
            b"machine copy_b(src: @[u8], dst: @[u8], base: u64) -> u64 requires base <= dst.length && src.length <= dst.length - base { src.length }\nmachine bad(root: @[u8], out: @[u8]) -> u64 { copy_b(root, out, 0u64) }\nmachine main() -> u8 { let a: [u8; 1] = [0u8]; let _r: u64 = bad(@a[..], @a[..]); 42 }\n",
            2,
            b"copy_b(root, out, 0u64)",
        ),
        neg_case(
            "slice-extent-nonzero-addend-not-zero-refused",
            b"machine copy_b(src: @[u8], dst: @[u8], base: u64) -> u64 requires base <= dst.length && src.length <= dst.length - base { src.length }\nmachine bad(root: @[u8], out: @[u8]) -> u64 {\n    transition root.length <= out.length && 1u64 <= out.length { true -> copy_b(root, out, 1u64), _ -> 0u64 }\n}\nmachine main() -> u8 { let a: [u8; 1] = [0u8]; let _r: u64 = bad(@a[..], @a[..]); 42 }\n",
            2,
            b"copy_b(root, out, 1u64)",
        ),
        neg_case(
            "slice-subrange-extent-past-end-refused",
            b"machine scan(s: @[u8], low: u64, span: u64) -> u64 requires low <= s.length && span <= s.length - low { span }\nmachine bad(arr: @[u8; 8], count: u64) -> u64 requires count < 8u64 { scan(@arr[0u64..count], 0u64, count + 1u64) }\nmachine main() -> u8 { let a: [u8; 8] = [0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8]; let _r: u64 = bad(@a, 2u64); 42 }\n",
            2,
            b"scan(@arr[0u64..count], 0u64, count + 1u64)",
        ),
        neg_case(
            "slice-subrange-nonzero-start-extent-refused",
            b"machine scan(s: @[u8], low: u64, span: u64) -> u64 requires low <= s.length && span <= s.length - low { span }\nmachine bad(arr: @[u8; 8], count: u64) -> u64 requires count >= 1u64 && count <= 8u64 { scan(@arr[1u64..count], 0u64, count) }\nmachine main() -> u8 { let a: [u8; 8] = [0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8]; let _r: u64 = bad(@a, 2u64); 42 }\n",
            2,
            b"scan(@arr[1u64..count], 0u64, count)",
        ),
        neg_case(
            "sum-strict-within-carrier-inclusive-refused",
            b"machine bad(s: @[u8], low: u64, half: u64) -> u64 requires low <= s.length {\n    match half <= s.length - low {\n        true -> { let mid: u64 = low + half; mid + 1u64 },\n        _ -> 0u64\n    }\n}\nmachine main() -> u8 { let a: [u8; 2] = [0u8, 0u8]; let _r: u64 = bad(@a[..], 0u64, 1u64); 42 }\n",
            2,
            b"+ 1u64",
        ),
        neg_case(
            "slice-split-conservation-extra-addend-refused",
            b"machine scan(s: @[u8], low: u64, span: u64) -> u64 requires low <= s.length && span <= s.length - low { low }\nmachine bad(s: @[u8], low: u64, span: u64) -> u64 requires low <= s.length && span <= s.length - low {\n    match span == 0u64 {\n        true -> low,\n        false -> {\n            let rem: u64 = span - 1u64;\n            let half: u64 = span / 2u64;\n            match half <= rem && half < s.length - low {\n                true -> {\n                    let mid: u64 = low + half;\n                    match mid + 1u64 < s.length {\n                        true -> scan(s, mid + 2u64, rem - half),\n                        _ -> low\n                    }\n                },\n                _ -> low\n            }\n        }\n    }\n}\nmachine main() -> u8 { let a: [u8; 4] = [0u8,0u8,0u8,0u8]; let _r: u64 = bad(@a[..], 0u64, 4u64); 42 }\n",
            2,
            b"scan(s, mid + 2u64, rem - half)",
        ),
    ]

    return (
        [("nested-readonly-match-chained-rank-ne-slice-subrange-and-split-extent", pos_pkt, 42)],
        neg_cases,
    )


def bare_result_subrange_call_param_ceiling_place_ne_u64_upper_and_signed_i64_guard_cases():
    pos_src = b"""const LIM: u64 = 16u64;
const BUF_MAX: u64 = 32u64;

machine find_slot(s: @[u8], target: u8) -> u64
    ensures result <= s.length
{
    match s.length > 0u64 && s[0u64] == target {
        true -> 0u64,
        _ -> s.length
    }
}

machine accept_slot(idx: u64, count: u64) -> u64
    requires idx <= count
{
    idx
}

machine check_bare_subrange(arr: @[u8; 8], count: u64, target: u8) -> u64
    requires count <= 8u64
{
    let slot: u64 = find_slot(@arr[0u64..count], target);
    accept_slot(slot, count)
}

machine clamp_walk(pos: u64, limit: u64) -> u64
    requires pos <= limit
    ensures result <= limit
{
    pos
}

machine clamp_from_const(pos: u64, raw_limit: u64) -> u64
    ensures result <= LIM
{
    let limit: u64 = match raw_limit <= LIM {
        true -> raw_limit,
        _ -> LIM
    };
    let start: u64 = match pos <= limit {
        true -> pos,
        _ -> limit
    };
    clamp_walk(start, limit)
}

machine match_four(buf: @[u8; 32], s: u64) -> bool {
    match s <= BUF_MAX - 4u64 {
        true -> buf[s] == 65u8 && buf[s + 1u64] == 66u8 && buf[s + 2u64] == 67u8 && buf[s + 3u64] == 68u8,
        _ -> false
    }
}

machine check_ne_ceiling(text: @[u8; 32], len: u64, pos: u64) -> u8 {
    let clamped: u64 = match len <= BUF_MAX {
        true -> len,
        _ -> BUF_MAX
    };
    transition pos < clamped {
        false -> 0u8,
        _ -> {
            let width_start: u64 = pos + 1u64;
            transition width_start == clamped {
                true -> 1u8,
                _ -> text[width_start]
            }
        }
    }
}

machine checked_add_i64(a: i64, b: i64) -> i64 {
    match b >= 0i64 {
        true ->
            match a <= 9223372036854775807i64 - b {
                true -> a + b,
                _ -> 0i64
            },
        _ ->
            match a >= -9223372036854775808i64 - b {
                true -> a + b,
                _ -> 0i64
            }
    }
}

machine checked_sub_i64(a: i64, b: i64) -> i64 {
    match b >= 0i64 {
        true ->
            match a >= -9223372036854775808i64 + b {
                true -> a - b,
                _ -> 0i64
            },
        _ ->
            match a <= 9223372036854775807i64 + b {
                true -> a - b,
                _ -> 0i64
            }
    }
}

machine checked_mul_i64(a: i64, b: i64) -> i64 {
    match a >= -3037000499i64 && a <= 3037000499i64 && b >= -3037000499i64 && b <= 3037000499i64 {
        true -> a * b,
        _ -> 0i64
    }
}

machine main() -> u8 {
    let small: [u8; 8] = [9u8, 1u8, 2u8, 3u8, 4u8, 5u8, 6u8, 7u8];
    let s1: u64 = check_bare_subrange(@small, 5u64, 9u8);
    let s2: u64 = check_bare_subrange(@small, 5u64, 99u8);
    let c1: u64 = clamp_from_const(12u64, 20u64);
    let buf: [u8; 32] = [
        65u8, 66u8, 67u8, 68u8, 54u8, 0u8, 0u8, 0u8,
        0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8,
        0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8,
        0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8
    ];
    let m4: bool = match_four(@buf, 0u64);
    let ne: u8 = check_ne_ceiling(@buf, 5u64, 3u64);
    let a1: i64 = checked_add_i64(100i64, 23i64);
    let a2: i64 = checked_add_i64(-100i64, -23i64);
    let d1: i64 = checked_sub_i64(50i64, 8i64);
    let d2: i64 = checked_sub_i64(-50i64, -8i64);
    let p1: i64 = checked_mul_i64(3000000000i64, 3000000000i64);
    transition (s1 == 0u64) && (s2 == 5u64) && (c1 == 12u64) && m4 && (ne == 54u8)
        && (a1 == 123i64) && (a2 == -123i64) && (d1 == 42i64) && (d2 == -42i64)
        && (p1 == 9000000000000000000i64) {
        true -> 42,
        _ -> 1
    }
}
"""
    pos_pkt = encode([("app", 0)], [], [(0, pos_src)], 0, b"main", paths=["main.omg"])[0]

    def neg_case(name, code, status, needle):
        pkt, _, _, rows = encode([("app", 0)], [], [(0, code)], 0, b"main", paths=["main.omg"])
        return (name, pkt, (status, rows[0][1] + code.index(needle)))

    neg_cases = [
        neg_case(
            "bare-scalar-subrange-mut-refused",
            b"machine find_slot(s: @[u8]) -> u64 ensures result <= s.length { s.length }\nmachine accept_slot(idx: u64, count: u64) -> u64 requires idx <= count { idx }\nmachine bad(arr: @[u8; 8], count: u64) -> u64 requires count <= 8u64 {\n    mutable slot: u64 = find_slot(@arr[0u64..count]);\n    slot = 9u64;\n    accept_slot(slot, count)\n}\nmachine main() -> u8 { let a: [u8; 8] = [0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8]; let _r: u64 = bad(@a, 2u64); 42 }\n",
            2,
            b"accept_slot(slot, count)",
        ),
        neg_case(
            "call-param-upper-exceeds-const-refused",
            b"const LIM: u64 = 16u64;\nmachine walk(pos: u64, limit: u64) -> u64 requires pos <= limit ensures result <= limit { pos }\nmachine bad(pos: u64, raw: u64) -> u64\n    ensures result <= LIM\n{\n    let limit: u64 = match raw <= 17u64 { true -> raw, _ -> 17u64 };\n    let start: u64 = match pos <= limit { true -> pos, _ -> limit };\n    walk(start, limit)\n}\nmachine main() -> u8 { let _r: u64 = bad(0u64, 17u64); 42 }\n",
            2,
            b"ensures result <= LIM",
        ),
        neg_case(
            "place-sub-const-off-by-one-refused",
            b"const BUF_MAX: u64 = 32u64;\nmachine bad(buf: @[u8; 32], s: u64) -> u8 {\n    match s <= BUF_MAX - 4u64 { true -> buf[s + 4u64], _ -> 0u8 }\n}\nmachine main() -> u8 { let b: [u8; 32] = [0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8]; bad(@b, 0u64) }\n",
            2,
            b"machine bad(",
        ),
        neg_case(
            "place-ne-ceiling-missing-ne-refused",
            b"const BUF_MAX: u64 = 32u64;\nmachine bad(text: @[u8; 32], len: u64, pos: u64) -> u8 {\n    let clamped: u64 = match len <= BUF_MAX { true -> len, _ -> BUF_MAX };\n    transition pos < clamped {\n        false -> 0u8,\n        _ -> { let w: u64 = pos + 1u64; text[w] }\n    }\n}\nmachine main() -> u8 { let b: [u8; 32] = [0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8]; bad(@b, 5u64, 3u64) }\n",
            2,
            b"machine bad(",
        ),
        neg_case(
            "place-ne-ceiling-mutated-peer-refused",
            b"const BUF_MAX: u64 = 32u64;\nmachine bad(text: @[u8; 32], len: u64, pos: u64) -> u8 {\n    mutable clamped: u64 = match len <= BUF_MAX { true -> len, _ -> BUF_MAX };\n    transition pos < clamped {\n        false -> 0u8,\n        _ -> {\n            mutable w: u64 = pos + 1u64;\n            transition w == clamped {\n                true -> 1u8,\n                _ -> { w = 32u64; text[w] }\n            }\n        }\n    }\n}\nmachine main() -> u8 { let b: [u8; 32] = [0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8]; bad(@b, 5u64, 3u64) }\n",
            2,
            b"machine bad(",
        ),
        neg_case(
            "signed-i64-max-sub-unguarded-b-refused",
            b"machine bad(b: i64) -> i64 { 9223372036854775807i64 - b }\nmachine main() -> u8 { let _r: i64 = bad(1i64); 42 }\n",
            2,
            b"- b",
        ),
        neg_case(
            "signed-i64-min-sub-nonneg-b-refused",
            b"machine bad(b: i64) -> i64 {\n    match b >= 0i64 { true -> -9223372036854775808i64 - b, _ -> 0i64 }\n}\nmachine main() -> u8 { let _r: i64 = bad(1i64); 42 }\n",
            2,
            b"- b",
        ),
        neg_case(
            "signed-i64-add-without-max-diff-guard-refused",
            b"machine bad(a: i64, b: i64) -> i64 {\n    match b >= 0i64 { true -> a + b, _ -> 0i64 }\n}\nmachine main() -> u8 { let _r: i64 = bad(1i64, 2i64); 42 }\n",
            2,
            b"+ b",
        ),
        neg_case(
            "signed-i64-sub-without-min-sum-guard-refused",
            b"machine bad(a: i64, b: i64) -> i64 {\n    match b >= 0i64 { true -> a - b, _ -> 0i64 }\n}\nmachine main() -> u8 { let _r: i64 = bad(1i64, 2i64); 42 }\n",
            2,
            b"- b",
        ),
        neg_case(
            "signed-i64-mul-above-sqrt-refused",
            b"machine bad(a: i64, b: i64) -> i64 {\n    match a >= -3037000500i64 && a <= 3037000500i64 && b >= -3037000500i64 && b <= 3037000500i64 {\n        true -> a * b,\n        _ -> 0i64\n    }\n}\nmachine main() -> u8 { let _r: i64 = bad(1i64, 2i64); 42 }\n",
            2,
            b"* b",
        ),
    ]

    return (
        [("bare-result-subrange-call-param-ceiling-place-ne-u64-upper-and-signed-i64-guard", pos_pkt, 42)],
        neg_cases,
    )


def subword_unsigned_literal_rank_derived_lower_guarded_strict_and_subrange_index_cases():
    """Verify PR 73 rules:
    1. Subword unsigned (u16) checked addition/multiplication and subword record field guard_place.
    2. Call `ensures result >= param` propagation in `rank_at_least_entry`.
    3. Literal step arguments in increasing difference measures (`limit - param`, `slice.length - param`).
    4. Two-step `guard_derived_lower_order` chaining across equality and ordering guards.
    5. `entry_guarded_strict_order` combining entry `<=` with preserved guarded `<` for index + offset.
    6. Dynamic `SliceSubrange` index proof (`@arr[1u64..last]` with `last - 1u64 <= slice.length`).
    """
    pos_src = b"""\
const MAX_DEPTH: u16 = 256u16;

data Cursor [copy] {
    depth: u16;
}

data Span [copy] {
    start: u64;
    end: u64;
}

machine deepen(c: Cursor) -> u16 {
    match c.depth < MAX_DEPTH {
        true -> c.depth + 1u16,
        _ -> MAX_DEPTH
    }
}

machine scale_u16(x: u16) -> u16 {
    match x <= 100u16 {
        true -> x * 3u16,
        _ -> 300u16
    }
}

machine skip_forward(pos: u64, lim: u64) -> u64
    requires pos <= lim
    ensures result >= pos && result <= lim
{
    pos
}

machine rank_call_and_lit(pos: u64, lim: u64, declared: u64) -> u64
    requires pos <= lim && declared <= 1u64
    terminates by 1u64 - declared
{
    transition declared != 0u64 {
        true -> pos,
        _ -> {
            transition pos < lim {
                false -> pos,
                true -> {
                    let after: u64 = skip_forward(pos + 1u64, lim);
                    transition after < lim {
                        true -> rank_call_and_lit(after + 1u64, lim, 1u64),
                        _ -> after
                    }
                }
            }
        }
    }
}

machine rank_call_step(pos: u64, lim: u64) -> u64
    requires pos <= lim
    terminates by lim - pos
{
    transition pos < lim {
        false -> pos,
        true -> {
            let after: u64 = skip_forward(pos + 1u64, lim);
            transition after < lim {
                true -> rank_call_step(after + 1u64, lim),
                _ -> after
            }
        }
    }
}

machine check_span(a: u64, b: u64) -> u64
    requires a <= b
{
    b - a
}

machine slice_lit_and_derived_chain(
    bytes: @[u8],
    tok: Span,
    idx: u64,
    span_start: u64,
    span_end: u64
) -> u64
    requires idx <= bytes.length, span_start <= span_end
    terminates by bytes.length - idx
{
    transition idx < bytes.length {
        false -> check_span(span_start, span_end),
        true -> {
            match tok.start <= tok.end {
                false -> 0u64,
                true ->
                    match idx == 0u64 {
                        true -> slice_lit_and_derived_chain(bytes, tok, 1u64, tok.start, tok.end),
                        false ->
                            match tok.start == span_end {
                                false -> check_span(span_start, span_end),
                                true -> check_span(span_start, tok.end)
                            }
                    }
            }
        }
    }
}

machine copy_filtered(
    out: @mutable [u64],
    outer_count: u64,
    scan_index: u64,
    written_count: u64
) -> u64
    requires outer_count <= out.length, scan_index <= outer_count, written_count <= scan_index
    terminates by outer_count - scan_index
{
    transition scan_index < outer_count {
        false -> written_count,
        true -> {
            out[written_count] = scan_index;
            copy_filtered(out, outer_count, scan_index + 1u64, written_count + 1u64)
        }
    }
}

machine take_subrange(s: @[u64], n: u64) -> u64
    requires n <= s.length
{
    n
}

machine call_subrange_diff(arr: @[u64; 8], last: u64) -> u64 {
    transition last > 1u64 && last <= 8u64 {
        false -> 0u64,
        true -> {
            let interior: u64 = last - 1u64;
            take_subrange(@arr[1u64..last], interior)
        }
    }
}

machine main() -> u8 {
    let d: u16 = deepen(Cursor { depth: 9u16 });
    let sc: u16 = scale_u16(4u16);
    let r1: u64 = rank_call_and_lit(0u64, 4u64, 0u64);
    let r2: u64 = rank_call_step(0u64, 4u64);
    let b: [u8; 2] = [1u8, 2u8];
    let r3: u64 = slice_lit_and_derived_chain(@b[..], Span { start: 2u64, end: 5u64 }, 0u64, 1u64, 2u64);
    mutable out: [u64; 4] = [0u64, 0u64, 0u64, 0u64];
    let r4: u64 = copy_filtered(@mutable out[..], 3u64, 0u64, 0u64);
    let arr: [u64; 8] = [0u64, 1u64, 2u64, 3u64, 4u64, 5u64, 6u64, 7u64];
    let r5: u64 = call_subrange_diff(@arr, 6u64);
    match d == 10u16 && sc == 12u16 && r1 == 2u64 && r2 == 4u64 && r3 == 3u64 && r4 == 3u64 && r5 == 5u64 {
        true -> 42,
        false -> 1
    }
}
"""
    pos_pkt = encode([("app", 0)], [], [(0, pos_src)], 0, b"main", paths=["main.omg"])[0]

    def neg_case(name, src, code, marker):
        pkt, _, _, rows = encode([("app", 0)], [], [(0, src)], 0, b"main", paths=["main.omg"])
        return (name, pkt, (code, rows[0][1] + src.index(marker)))

    neg_cases = [
        neg_case(
            "u16-field-add-unguarded-refused",
            b"data Cursor [copy] { depth: u16; }\nmachine bad(c: Cursor) -> u16 { c.depth + 1u16 }\nmachine main() -> u8 { let _r: u16 = bad(Cursor { depth: 0u16 }); 42 }\n",
            2,
            b"+ 1u16",
        ),
        neg_case(
            "u16-mul-overflow-guard-refused",
            b"machine bad(x: u16) -> u16 { match x <= 30000u16 { true -> x * 3u16, _ -> 0u16 } }\nmachine main() -> u8 { let _r: u16 = bad(1u16); 42 }\n",
            2,
            b"* 3u16",
        ),
        neg_case(
            "rank-call-without-lower-ensures-refused",
            b"machine skip_no_lower(pos: u64, lim: u64) -> u64 requires pos <= lim ensures result <= lim { pos }\nmachine bad(pos: u64, lim: u64) -> u64 requires pos <= lim terminates by lim - pos {\n    transition pos < lim {\n        false -> pos,\n        true -> {\n            let after: u64 = skip_no_lower(pos + 1u64, lim);\n            transition after < lim { true -> bad(after + 1u64, lim), _ -> after }\n        }\n    }\n}\nmachine main() -> u8 { let _r: u64 = bad(0u64, 2u64); 42 }\n",
            2,
            b"bad(after + 1u64",
        ),
        neg_case(
            "rank-const-lit-without-zero-guard-refused",
            b"machine bad(declared: u64) -> u64 requires declared <= 1u64 terminates by 1u64 - declared {\n    bad(1u64)\n}\nmachine main() -> u8 { let _r: u64 = bad(0u64); 42 }\n",
            2,
            b"bad(1u64)",
        ),
        neg_case(
            "rank-slice-lit-exceeding-proven-length-refused",
            b"machine bad(bytes: @[u8], idx: u64) -> u64 requires idx <= bytes.length terminates by bytes.length - idx {\n    transition idx < bytes.length {\n        false -> idx,\n        true -> match idx == 0u64 { true -> bad(bytes, 2u64), false -> idx }\n    }\n}\nmachine main() -> u8 { let b: [u8; 2] = [1u8, 2u8]; let _r: u64 = bad(@b[..], 0u64); 42 }\n",
            2,
            b"bad(bytes, 2u64)",
        ),
        neg_case(
            "derived-lower-order-missing-eq-link-refused",
            b"data Span [copy] { start: u64; end: u64; }\nmachine check_span(a: u64, b: u64) -> u64 requires a <= b { b - a }\nmachine bad(tok: Span, span_start: u64, span_end: u64) -> u64 requires span_start <= span_end {\n    match tok.start <= tok.end { false -> 0u64, true -> check_span(span_start, tok.end) }\n}\nmachine main() -> u8 { let _r: u64 = bad(Span { start: 1u64, end: 2u64 }, 0u64, 1u64); 42 }\n",
            2,
            b"check_span(span_start, tok.end)",
        ),
        neg_case(
            "entry-guarded-strict-inclusive-guard-refused",
            b"machine bad(out: @mutable [u64], outer_count: u64, scan_index: u64, written_count: u64) -> u64\n    requires outer_count <= out.length, scan_index <= outer_count, written_count <= scan_index\n{\n    transition scan_index <= outer_count {\n        false -> written_count,\n        true -> { out[written_count] = scan_index; written_count }\n    }\n}\nmachine main() -> u8 { mutable out: [u64; 4] = [0u64, 0u64, 0u64, 0u64]; let _r: u64 = bad(@mutable out[..], 3u64, 0u64, 0u64); 42 }\n",
            2,
            b"out[written_count]",
        ),
        neg_case(
            "subrange-index-exceeding-diff-refused",
            b"machine take_subrange(s: @[u64], n: u64) -> u64 requires n <= s.length { n }\nmachine bad(arr: @[u64; 8], last: u64) -> u64 {\n    transition last > 1u64 && last <= 8u64 {\n        false -> 0u64,\n        true -> take_subrange(@arr[1u64..last], last)\n    }\n}\nmachine main() -> u8 { let arr: [u64; 8] = [0u64,1u64,2u64,3u64,4u64,5u64,6u64,7u64]; let _r: u64 = bad(@arr, 6u64); 42 }\n",
            2,
            b"take_subrange(@arr[1u64..last], last)",
        ),
    ]

    return (
        [("subword-unsigned-literal-rank-derived-lower-guarded-strict-and-subrange-index", pos_pkt, 42)],
        neg_cases,
    )


def subrange_extent_chained_ceiling_shifted_call_u64_eq_and_offset_rank_cases():
    """Cover non-zero subrange slice extents, chained clamp and subtraction ceilings,
    shifted call-result strict order under !=, u64 entry equations with successor bounds,
    OffsetOrder entry bounds, shifted-limit difference ranks, and guarded descending places."""
    pos_src = b"""
data Node [copy] { kind: u32; left: u64; }

machine find_slot(s: @[u64], lo: u64, rem: u64) -> u64
    requires lo <= s.length && rem <= s.length - lo
    ensures result <= s.length
{
    lo + rem
}

machine clamp_and_sub_ceiling(arr: @[u64; 8], tlen: u64, sp: u64, ep: u64) -> u64 {
    let limit: u64 = match tlen <= 8u64 { true -> tlen, _ -> 8u64 };
    let e_pos: u64 = match ep <= limit { true -> ep, _ -> limit };
    let a: u64 = match sp < e_pos { true -> arr[sp], _ -> 0u64 };
    transition limit > 2u64 {
        false -> a,
        true -> {
            let last: u64 = limit - 1u64;
            let interior: u64 = last - 1u64;
            let slot: u64 = find_slot(@arr[1u64..last], 0u64, interior);
            let b: u64 = match slot < interior {
                true -> arr[slot + 1u64],
                false -> slot
            };
            match a < 100u64 && b < 100u64 {
                true -> a + b,
                false -> 0u64
            }
        }
    }
}

machine advance_up_to(lim: u64, cur: u64) -> u64
    requires cur <= lim
    ensures result <= lim
{
    cur
}

machine consume_step(lim: u64, idx: u64) -> u64
    requires idx <= lim
{
    idx
}

machine advance_ne_step(lim: u64, cur: u64) -> u64
    requires cur <= lim && lim < 100u64
{
    let next: u64 = advance_up_to(lim, cur);
    transition next == lim {
        true -> next,
        _ -> consume_step(lim, next + 1u64)
    }
}

machine take_pos(s: @[u64], pos: u64) -> u64
    requires pos <= s.length
{
    pos
}

machine u64_eq_succ(s: @[u64], idx: u64, next: u64) -> u64
    requires idx < s.length, next == idx + 1u64
{
    take_pos(s, next)
}

machine peel_nodes(nodes: @[Node], idx: u64) -> u64
    requires idx < nodes.length
    ensures result < nodes.length
    terminates by idx
{
    let n: Node = nodes[idx];
    transition n.kind == 1u32 && n.left < idx {
        true -> peel_nodes(nodes, n.left),
        false -> idx
    }
}

machine scan_inclusive(nodes: @[Node], root: u64, scan: u64, acc: u64) -> u64
    requires root < nodes.length, root < 16u64, scan <= root + 1u64
    terminates by (root + 1u64 - scan)
{
    transition scan <= root {
        false -> acc,
        true -> {
            let _n: Node = nodes[scan];
            let next_acc: u64 = match acc < 100u64 { true -> acc + 1u64, false -> acc };
            scan_inclusive(nodes, root, scan + 1u64, next_acc)
        }
    }
}

machine main() -> u8 {
    let arr: [u64; 8] = [10u64, 1u64, 2u64, 3u64, 4u64, 5u64, 6u64, 7u64];
    let r1: u64 = clamp_and_sub_ceiling(@arr, 6u64, 0u64, 5u64);
    let r2: u64 = advance_ne_step(5u64, 2u64);
    let r3: u64 = u64_eq_succ(@arr[..], 3u64, 4u64);
    let nodes: [Node; 3] = [
        Node { kind: 0u32, left: 0u64 },
        Node { kind: 1u32, left: 0u64 },
        Node { kind: 1u32, left: 1u64 }
    ];
    let r4: u64 = peel_nodes(@nodes[..], 2u64);
    let r5: u64 = scan_inclusive(@nodes[..], 2u64, 0u64, 0u64);
    match r1 == 14u64 && r2 == 3u64 && r3 == 4u64 && r4 == 0u64 && r5 == 3u64 {
        true -> 42,
        false -> 1
    }
}
"""
    pos_pkt = encode([("app", 0)], [], [(0, pos_src)], 0, b"main", paths=["main.omg"])[0]

    def neg_case(name, src, code, marker):
        pkt, _, _, rows = encode([("app", 0)], [], [(0, src)], 0, b"main", paths=["main.omg"])
        return (name, pkt, (code, rows[0][1] + src.index(marker)))

    neg_cases = [
        neg_case(
            "subrange-extent-rem-exceeds-diff-refused",
            b"machine find_slot(s: @[u64], lo: u64, rem: u64) -> u64 requires lo <= s.length && rem <= s.length - lo { lo + rem }\nmachine bad(arr: @[u64; 8], last: u64) -> u64 {\n    transition last > 1u64 && last <= 8u64 { false -> 0u64, true -> find_slot(@arr[1u64..last], 0u64, last) }\n}\nmachine main() -> u8 { let arr: [u64; 8] = [0u64,1u64,2u64,3u64,4u64,5u64,6u64,7u64]; let _r: u64 = bad(@arr, 6u64); 42 }\n",
            2,
            b"find_slot(@arr[1u64..last], 0u64, last)",
        ),
        neg_case(
            "subrange-extent-nonzero-lo-refused",
            b"machine find_slot(s: @[u64], lo: u64, rem: u64) -> u64 requires lo <= s.length && rem <= s.length - lo { lo + rem }\nmachine bad(arr: @[u64; 8], last: u64) -> u64 {\n    transition last > 2u64 && last <= 8u64 {\n        false -> 0u64,\n        true -> { let interior: u64 = last - 1u64; find_slot(@arr[1u64..last], 1u64, interior) }\n    }\n}\nmachine main() -> u8 { let arr: [u64; 8] = [0u64,1u64,2u64,3u64,4u64,5u64,6u64,7u64]; let _r: u64 = bad(@arr, 6u64); 42 }\n",
            2,
            b"find_slot(@arr[1u64..last], 1u64, interior)",
        ),
        neg_case(
            "chained-clamp-unbounded-outer-refused",
            b"machine bad(arr: @[u64; 8], tlen: u64, sp: u64, ep: u64) -> u64 {\n    let e_pos: u64 = match ep <= tlen { true -> ep, _ -> tlen };\n    transition sp < e_pos { true -> arr[sp], _ -> 0u64 }\n}\nmachine main() -> u8 { let arr: [u64; 8] = [0u64,1u64,2u64,3u64,4u64,5u64,6u64,7u64]; let _r: u64 = bad(@arr, 4u64, 0u64, 2u64); 42 }\n",
            2,
            b"machine bad(",
        ),
        neg_case(
            "sub-ceiling-off-by-one-index-refused",
            b"machine bad(arr: @[u64; 8], tlen: u64, slot: u64) -> u64 {\n    let limit: u64 = match tlen <= 8u64 { true -> tlen, _ -> 8u64 };\n    transition limit > 1u64 {\n        false -> 0u64,\n        true -> { let last: u64 = limit - 1u64; match slot <= last { true -> arr[slot + 1u64], false -> 0u64 } }\n    }\n}\nmachine main() -> u8 { let arr: [u64; 8] = [0u64,1u64,2u64,3u64,4u64,5u64,6u64,7u64]; let _r: u64 = bad(@arr, 6u64, 0u64); 42 }\n",
            2,
            b"machine bad(",
        ),
        neg_case(
            "shifted-call-order-without-ne-guard-refused",
            b"machine advance_up_to(lim: u64, cur: u64) -> u64 requires cur <= lim ensures result <= lim { cur }\nmachine consume_step(lim: u64, idx: u64) -> u64 requires idx <= lim { idx }\nmachine bad(lim: u64, cur: u64) -> u64 requires cur <= lim && lim < 100u64 {\n    let next: u64 = advance_up_to(lim, cur);\n    consume_step(lim, next + 1u64)\n}\nmachine main() -> u8 { let _r: u64 = bad(5u64, 2u64); 42 }\n",
            2,
            b"consume_step(lim, next + 1u64)",
        ),
        neg_case(
            "u64-equation-mismatched-step-refused",
            b"machine u64_eq_succ(s: @[u64], idx: u64, next: u64) -> u64 requires idx < s.length, next == idx + 1u64 { next }\nmachine bad(s: @[u64], idx: u64) -> u64 requires idx < s.length {\n    match idx + 1u64 < s.length { true -> u64_eq_succ(s, idx, idx + 2u64), false -> 0u64 }\n}\nmachine main() -> u8 { let arr: [u64; 4] = [0u64,1u64,2u64,3u64]; let _r: u64 = bad(@arr[..], 0u64); 42 }\n",
            2,
            b"u64_eq_succ(s, idx, idx + 2u64)",
        ),
        neg_case(
            "offset-order-unbounded-rhs-overflow-refused",
            b"machine callee(root: u64, scan: u64) -> u64 requires scan <= root + 1u64 { scan }\nmachine bad(root: u64) -> u64 { callee(root, 0u64) }\nmachine main() -> u8 { let _r: u64 = bad(2u64); 42 }\n",
            2,
            b"callee(root, 0u64)",
        ),
        neg_case(
            "shifted-param-rank-unguarded-step-refused",
            b"machine bad(root: u64, scan: u64) -> u64 requires root < 16u64, scan <= root + 1u64 terminates by (root + 1u64 - scan) {\n    bad(root, scan + 1u64)\n}\nmachine main() -> u8 { let _r: u64 = bad(2u64, 0u64); 42 }\n",
            2,
            b"bad(root, scan + 1u64)",
        ),
        neg_case(
            "descending-place-non-strict-guard-refused",
            b"data Node [copy] { left: u64; }\nmachine bad(nodes: @[Node], idx: u64) -> u64 requires idx < nodes.length terminates by idx {\n    let n: Node = nodes[idx];\n    transition n.left <= idx { true -> bad(nodes, n.left), false -> idx }\n}\nmachine main() -> u8 { let nodes: [Node; 2] = [Node { left: 0u64 }, Node { left: 0u64 }]; let _r: u64 = bad(@nodes[..], 1u64); 42 }\n",
            2,
            b"bad(nodes, n.left)",
        ),
    ]

    return (
        [("subrange-extent-chained-ceiling-shifted-call-u64-eq-and-offset-rank", pos_pkt, 42)],
        neg_cases,
    )


def stable_disjunct_and_weighted_pair_rank_cases():
    pos_src = b"""
machine has_dup(arr: @[u64; 8], len: u64, target: u64) -> bool requires len <= 8u64 {
    match len > 0u64 {
        true -> arr[0u64] == target,
        false -> false
    }
}

machine push_three_safe(arr: @[u64; 8], st: @mutable [u64; 64], idx: u64, ap: u64, top: u64) -> u64
    requires ap <= 8u64 && top <= 64u64
{
    match idx >= 8u64 || has_dup(arr, ap, idx) || top + 3u64 > 64u64 {
        true -> 0u64,
        false -> {
            st[top] = 10u64;
            st[top + 1u64] = 20u64;
            st[top + 2u64] = 12u64;
            match st[top] == 10u64 && st[top + 1u64] == 20u64 && st[top + 2u64] == 12u64 {
                true -> 42u64,
                false -> 0u64
            }
        }
    }
}

machine pair_guard_safe(arr: @[u64; 8], a: u64, b: u64) -> u64
    requires b <= 8u64
{
    match a >= b || has_dup(arr, b, a) {
        true -> 0u64,
        false -> arr[a]
    }
}

machine drain_weighted(rem: u64, sp: u64, acc: u64) -> u64
    requires rem <= 16u64 && sp <= 32u64 && acc <= 1000u64
    terminates by 33u64 * rem + sp
{
    transition sp > 0u64 {
        false -> acc,
        true -> {
            let top: u64 = sp - 1u64;
            let next_acc: u64 = match acc < 1000u64 { true -> acc + 1u64, false -> acc };
            transition top == 0u64 && rem > 0u64 {
                true -> {
                    let next_sp: u64 = 2u64;
                    drain_weighted(rem - 1u64, next_sp, next_acc)
                },
                false -> drain_weighted(rem, top, next_acc)
            }
        }
    }
}

machine main() -> u8 {
    let arr: [u64; 8] = [99u64, 5u64, 6u64, 7u64, 8u64, 9u64, 10u64, 11u64];
    mutable st: [u64; 64];
    let r1: u64 = push_three_safe(@arr, @mutable st, 1u64, 1u64, 10u64);
    let r2: u64 = pair_guard_safe(@arr, 1u64, 4u64);
    let r3: u64 = drain_weighted(2u64, 2u64, 0u64);
    match r1 == 42u64 && r2 == 5u64 && r3 == 6u64 {
        true -> 42,
        false -> 1
    }
}
"""
    pos_pkt = encode([("app", 0)], [], [(0, pos_src)], 0, b"main", paths=["main.omg"])[0]

    def neg_case(name, src, code, marker):
        pkt, _, _, rows = encode([("app", 0)], [], [(0, src)], 0, b"main", paths=["main.omg"])
        return (name, pkt, (code, rows[0][1] + src.index(marker)))

    neg_cases = [
        neg_case(
            "call-disjunct-mutable-local-refused",
            b"machine bump(x: @mutable u64) -> bool { $x = 64u64; false }\nmachine bad(st: @mutable [u64; 64]) -> u64 {\n    mutable top: u64 = 10u64;\n    match top >= 64u64 || bump(@mutable top) {\n        true -> 0u64,\n        false -> { st[top] = 1u64; st[top] }\n    }\n}\nmachine main() -> u8 { mutable st: [u64; 64]; let _r: u64 = bad(@mutable st); 42 }\n",
            2,
            b"machine bad(",
        ),
        neg_case(
            "call-disjunct-true-arm-refused",
            b"machine helper(x: u64) -> bool { x == 0u64 }\nmachine bad(st: @mutable [u64; 64], top: u64) -> u64 requires top <= 64u64 {\n    match helper(top) || top + 3u64 <= 64u64 {\n        true -> { st[top + 1u64] = 1u64; st[top + 1u64] },\n        false -> 0u64\n    }\n}\nmachine main() -> u8 { mutable st: [u64; 64]; let _r: u64 = bad(@mutable st, 10u64); 42 }\n",
            2,
            b"machine bad(",
        ),
        neg_case(
            "weighted-rank-missing-b-bound-refused",
            b"machine bad(rem: u64, sp: u64) -> u64 requires rem <= 16u64 terminates by 33u64 * rem + sp {\n    transition sp > 0u64 { true -> bad(rem, sp - 1u64), false -> 0u64 }\n}\nmachine main() -> u8 { let _r: u64 = bad(2u64, 2u64); 42 }\n",
            1,
            b"machine bad(",
        ),
        neg_case(
            "weighted-rank-u8-overflow-bound-refused",
            b"machine bad(rem: u8, sp: u8) -> u8 requires rem <= 7u8 && sp <= 32u8 terminates by 33u8 * rem + sp {\n    transition sp > 0u8 { true -> bad(rem, sp - 1u8), false -> 0u8 }\n}\nmachine main() -> u8 { bad(2u8, 2u8) }\n",
            1,
            b"machine bad(",
        ),
        neg_case(
            "weighted-rank-b-exceeds-weight-refused",
            b"machine bad(rem: u64, sp: u64) -> u64 requires rem <= 16u64 && sp <= 32u64 terminates by 33u64 * rem + sp {\n    transition rem > 0u64 { true -> bad(rem - 1u64, 33u64), false -> 0u64 }\n}\nmachine main() -> u8 { let _r: u64 = bad(2u64, 2u64); 42 }\n",
            2,
            b"bad(rem - 1u64, 33u64)",
        ),
        neg_case(
            "weighted-rank-nondecreasing-call-refused",
            b"machine bad(rem: u64, sp: u64) -> u64 requires rem <= 16u64 && sp <= 32u64 terminates by 33u64 * rem + sp {\n    bad(rem, sp)\n}\nmachine main() -> u8 { let _r: u64 = bad(2u64, 2u64); 42 }\n",
            2,
            b"bad(rem, sp)",
        ),
    ]

    return (
        [("stable-disjunct-and-weighted-pair-rank", pos_pkt, 42)],
        neg_cases,
    )


def record_field_orders_sums_modulo_and_ne_floor_cases():
    pos_src = b"""
data BitSpan [copy] {
    off: u64;
    width: u64;
    total: u64;
}

machine walk_span(s: BitSpan, first: u64, cur: u64) -> u64
    requires first <= cur
        && s.off <= s.total
        && s.width <= s.total - s.off
        && (s.total % 8u64) == 0u64
    terminates by cur - first
{
    let end: u64 = s.off + s.width;
    let rem: u64 = s.total - s.off;
    match cur == first {
        true -> match end == 12u64 && rem == 12u64 { true -> 36u64, false -> 0u64 },
        _ -> walk_span(s, first, cur - 1u64)
    }
}

machine run_span(s: BitSpan, first: u64, last: u64) -> u64 {
    match first <= last
        && s.off <= s.total
        && s.width <= s.total - s.off
        && (s.total % 8u64) == 0u64 {
        true -> walk_span(s, first, last),
        false -> 0u64
    }
}

machine mod_four_two(x: u64) -> u64 requires (x % 4u64) == 2u64 { x }

machine main() -> u8 {
    let s: BitSpan = BitSpan { off: 4u64, width: 8u64, total: 16u64 };
    let a: u64 = run_span(s, 1u64, 3u64);
    let b: u64 = mod_four_two(6u64);
    match a == 36u64 && b == 6u64 {
        true -> 42,
        false -> 1
    }
}
"""
    pos_pkt = encode([("app", 0)], [], [(0, pos_src)], 0, b"main", paths=["main.omg"])[0]

    def neg_case(name, src, code, marker):
        pkt, _, _, rows = encode([("app", 0)], [], [(0, src)], 0, b"main", paths=["main.omg"])
        return (name, pkt, (code, rows[0][1] + src.index(marker)))

    neg_cases = [
        neg_case(
            "record-field-order-missing-guard-refused",
            b"data Span [copy] { off: u64; total: u64; }\nmachine need(s: Span) -> u64 requires s.off <= s.total { s.total - s.off }\nmachine bad(s: Span) -> u64 { need(s) }\nmachine main() -> u8 { let _r: u64 = bad(Span { off: 1u64, total: 8u64 }); 42 }\n",
            2,
            b"need(s)",
        ),
        neg_case(
            "record-field-sum-missing-guard-refused",
            b"data Span [copy] { off: u64; width: u64; total: u64; }\nmachine need(s: Span) -> u64 requires s.off <= s.total && s.width <= s.total - s.off { s.off + s.width }\nmachine bad(s: Span) -> u64 requires s.off <= s.total { need(s) }\nmachine main() -> u8 { let _r: u64 = bad(Span { off: 1u64, width: 2u64, total: 8u64 }); 42 }\n",
            2,
            b"need(s)",
        ),
        neg_case(
            "record-field-sum-wrong-fields-refused",
            b"data Span [copy] { off: u64; width: u64; total: u64; }\nmachine bad(s: Span) -> u64 requires s.off <= s.total && s.width <= s.total - s.off { s.off + s.total }\nmachine main() -> u8 { let _r: u64 = bad(Span { off: 1u64, width: 2u64, total: 8u64 }); 42 }\n",
            2,
            b"+ s.total",
        ),
        neg_case(
            "modulo-equal-wrong-remainder-refused",
            b"data Span [copy] { total: u64; }\nmachine need(s: Span) -> u64 requires (s.total % 8u64) == 0u64 { s.total }\nmachine bad(s: Span) -> u64 { match (s.total % 8u64) == 4u64 { true -> need(s), false -> 0u64 } }\nmachine main() -> u8 { let _r: u64 = bad(Span { total: 4u64 }); 42 }\n",
            2,
            b"need(s)",
        ),
        neg_case(
            "modulo-equal-wrong-literal-refused",
            b"machine need(x: u64) -> u64 requires (x % 4u64) == 2u64 { x }\nmachine main() -> u8 { let _r: u64 = need(5u64); 42 }\n",
            2,
            b"need(5u64)",
        ),
        neg_case(
            "inclusive-order-sub-without-ne-guard-refused",
            b"machine bad(first: u64, cur: u64) -> u64 requires first <= cur { cur - 1u64 }\nmachine main() -> u8 { let _r: u64 = bad(0u64, 0u64); 42 }\n",
            2,
            b"- 1u64",
        ),
    ]

    return (
        [("record-field-orders-sums-modulo-and-ne-floor", pos_pkt, 42)],
        neg_cases,
    )


def result_field_lower_pair_bool_match_and_match_step_cases():
    pos_src = b"""data ScanOut [copy] {
    next_index: u64;
    added: u64;
}

machine scan_members(tokens: @[u32], token_index: u64, added: u64) -> ScanOut
    requires token_index <= tokens.length
    requires added <= token_index
    ensures result.next_index >= token_index
    ensures result.next_index <= tokens.length
    ensures result.added <= result.next_index
    terminates by tokens.length - token_index
{
    let n: u64 = tokens.length;
    transition token_index < n {
        false -> ScanOut { next_index: token_index, added: added },
        true -> {
            match tokens[token_index] == 1u32 {
                false -> ScanOut { next_index: token_index, added: added },
                true -> {
                    let after: u64 = token_index + 1u64;
                    transition after < n {
                        false -> ScanOut { next_index: after, added: added + 1u64 },
                        true -> {
                            let sep: u32 = tokens[after];
                            let next_index: u64 = match sep == 2u32 || sep == 3u32 {
                                true -> after + 1u64,
                                false -> after
                            };
                            scan_members(tokens, next_index, added + 1u64)
                        }
                    }
                }
            }
        }
    }
}

machine opt_step(after_kw: u64, has_label: bool, limit: u64) -> u64
    requires after_kw < limit
    ensures result >= after_kw
    ensures result <= limit
{
    match has_label {
        true -> after_kw + 1u64,
        false -> after_kw
    }
}

data DriverOut [copy] {
    reaches: u64;
    other: u64;
}

machine driver(tokens: @[u32], idx: u64, reaches: u64, other: u64) -> DriverOut
    requires idx <= tokens.length
    requires reaches <= idx
    requires other <= idx
    terminates by tokens.length - idx
{
    let n: u64 = tokens.length;
    transition idx < n {
        false -> DriverOut { reaches: reaches, other: other },
        true -> {
            let tok: u32 = tokens[idx];
            match tok {
                10u32 -> {
                    let after_kw: u64 = idx + 1u64;
                    let has_q: bool = match after_kw < n {
                        true -> tokens[after_kw] == 99u32,
                        false -> false
                    };
                    let next_index: u64 = match has_q {
                        true -> after_kw + 1u64,
                        false -> after_kw
                    };
                    driver(tokens, next_index, reaches, other + 1u64)
                },
                20u32 -> {
                    let after_kw: u64 = idx + 1u64;
                    transition after_kw < n {
                        false -> DriverOut { reaches: reaches, other: other },
                        true -> {
                            let start: u64 = opt_step(after_kw, tokens[after_kw] == 99u32, n);
                            let scan: ScanOut = scan_members(tokens, start, reaches);
                            transition (tokens.length - scan.next_index) < (tokens.length - idx) {
                                true -> driver(tokens, scan.next_index, scan.added, other),
                                false -> DriverOut { reaches: reaches, other: other }
                            }
                        }
                    }
                },
                _ -> driver(tokens, idx + 1u64, reaches, other)
            }
        }
    }
}

machine main() -> u8 {
    let toks: [u32; 7] = [20u32, 99u32, 1u32, 2u32, 1u32, 10u32, 99u32];
    let out: DriverOut = driver(@toks[0..7], 0u64, 0u64, 0u64);
    transition out.reaches == 2u64 && out.other == 1u64 {
        true -> 42,
        _ -> 1
    }
}
"""
    pos_pkt = encode([("app", 0)], [], [(0, pos_src)], 0, b"main", paths=["main.omg"])[0]

    def neg_case(name, code, status, needle):
        pkt, _, _, rows = encode([("app", 0)], [], [(0, code)], 0, b"main", paths=["main.omg"])
        return (name, pkt, (status, rows[0][1] + code.index(needle)))

    neg_cases = [
        neg_case(
            "result-field-lower-unproved-refused",
            b"data R [copy] { next_index: u64; }\nmachine bad(idx: u64) -> R requires idx >= 1u64 ensures result.next_index >= idx { R { next_index: idx - 1u64 } }\nmachine main() -> u8 { let _r: R = bad(2u64); 42 }\n",
            2,
            b"ensures result.next_index >= idx",
        ),
        neg_case(
            "result-field-pair-swapped-refused",
            b"data R [copy] { next_index: u64; added: u64; }\nmachine bad(idx: u64, added: u64) -> R requires added <= idx && idx < 100u64 ensures result.added <= result.next_index { R { next_index: idx, added: added + 1u64 } }\nmachine main() -> u8 { let _r: R = bad(2u64, 2u64); 42 }\n",
            2,
            b"ensures result.added <= result.next_index",
        ),
        neg_case(
            "result-param-upper-plus-one-non-strict-refused",
            b"machine bad(x: u64, limit: u64) -> u64 requires x <= limit && limit < 100u64 ensures result <= limit { x + 1u64 }\nmachine main() -> u8 { let _r: u64 = bad(5u64, 5u64); 42 }\n",
            2,
            b"ensures result <= limit",
        ),
        neg_case(
            "bool-match-guard-mutable-refused",
            b"machine bad(s: @[u32]) -> u32 {\n    mutable x: u64 = 0u64;\n    let ok: bool = match x < s.length { true -> s[x] == 1u32, false -> false };\n    x = s.length;\n    match ok { true -> s[x], false -> 0u32 }\n}\nmachine main() -> u8 { let a: [u32; 2] = [1u32, 2u32]; let _r: u32 = bad(@a[0..2]); 42 }\n",
            2,
            b"s[x], false",
        ),
        neg_case(
            "bool-match-guard-non-false-fallback-refused",
            b"machine bad(s: @[u32], x: u64, flag: bool) -> u32 {\n    let ok: bool = match x < s.length { true -> s[x] == 1u32, false -> flag };\n    match ok { true -> s[x], false -> 0u32 }\n}\nmachine main() -> u8 { let a: [u32; 2] = [1u32, 2u32]; let _r: u32 = bad(@a[0..2], 2u64, true); 42 }\n",
            2,
            b"s[x], false",
        ),
        neg_case(
            "match-rank-non-strict-arm-refused",
            b"machine bad(s: @[u32], i: u64, flag: bool) -> u64 requires i <= s.length terminates by s.length - i {\n    transition i < s.length {\n        false -> i,\n        true -> {\n            let next: u64 = match flag { true -> i + 1u64, false -> i };\n            bad(s, next, flag)\n        }\n    }\n}\nmachine main() -> u8 { let a: [u32; 2] = [1u32, 2u32]; let _r: u64 = bad(@a[0..2], 0u64, false); 42 }\n",
            2,
            b"bad(s, next, flag)",
        ),
        neg_case(
            "result-field-lower-mutable-arg-refused",
            b"data R [copy] { next_index: u64; }\nmachine adv(s: @[u32], i: u64) -> R requires i <= s.length ensures result.next_index >= i && result.next_index <= s.length { R { next_index: i } }\nmachine need(idx: u64, cnt: u64) -> u64 requires cnt <= idx { cnt }\nmachine bad(s: @[u32]) -> u64 {\n    mutable start: u64 = 0u64;\n    match start <= s.length {\n        true -> { let scan: R = adv(s, start); start = s.length; need(scan.next_index, start) },\n        false -> 0u64\n    }\n}\nmachine main() -> u8 { let a: [u32; 2] = [1u32, 2u32]; let _r: u64 = bad(@a[0..2]); 42 }\n",
            2,
            b"need(scan.next_index, start)",
        ),
    ]

    return (
        [("result-field-lower-pair-bool-match-and-match-step", pos_pkt, 42)],
        neg_cases,
    )


def wide_sum_ceiling_and_mutable_midpoint_cases():
    pos_src = rb"""
const WIDE_CAP: u64 = 1000000000000u64;

data ChunkState [copy] {
    next_index: u64;
    item_count: u64;
    step: u64;
}

machine do_add_u64(a: u64, b: u64) -> u64
    requires a <= 18446744073709551615u64 - b
{
    a + b
}

machine sat_add_u64(a: u64, b: u64) -> u64 {
    transition a <= 18446744073709551615u64 - b {
        true -> do_add_u64(a, b),
        _ -> 18446744073709551615u64
    }
}

machine do_add_u32(a: u32, b: u32) -> u32
    requires a <= 4294967295u32 - b
{
    a + b
}

machine sat_add_u32(a: u32, b: u32) -> u32 {
    transition a <= 4294967295u32 - b {
        true -> do_add_u32(a, b),
        _ -> 4294967295u32
    }
}

machine need_u64_below_max(a: u64, b: u64) -> u64
    requires a + b <= 18446744073709551614u64
{
    (a + b) + 1u64
}

machine strict_wide_forward(a: u64, b: u64) -> u64
    requires a + b < 18446744073709551615u64
{
    need_u64_below_max(a, b)
}

machine const_wide_sum(a: u64, b: u64) -> u64
    requires a + b <= WIDE_CAP
{
    (a + b) + 1u64
}

machine claim_chunk(state: @mutable ChunkState) -> u64 {
    let start_index: u64 = state.next_index;
    match start_index >= state.item_count {
        true -> state.item_count,
        _ -> {
            let eff: u64 = match state.step == 0u64 {
                true -> 1u64,
                _ -> state.step
            };
            let rem: u64 = state.item_count - start_index;
            let take: u64 = match eff < rem {
                true -> eff,
                _ -> rem
            };
            let end_index: u64 = start_index + take;
            state.next_index = end_index;
            end_index
        }
    }
}

machine midpoint_mutable_upper(state: @mutable ChunkState) -> u64 {
    let start_index: u64 = state.next_index;
    match start_index < state.item_count {
        true -> {
            let rem: u64 = state.item_count - start_index;
            let half: u64 = rem / 2u64;
            start_index + half
        },
        _ -> start_index
    }
}

machine main() -> u8 {
    let s1: u64 = sat_add_u64(18446744073709551600u64, 15u64);
    let s2: u64 = sat_add_u64(18446744073709551600u64, 20u64);
    let s3: u32 = sat_add_u32(4294967290u32, 5u32);
    let s4: u64 = strict_wide_forward(1000000000000u64, 5u64);
    let s5: u64 = const_wide_sum(500000000000u64, 499999999999u64);
    mutable st: ChunkState = ChunkState { next_index: 10u64, item_count: 50u64, step: 12u64 };
    let e1: u64 = claim_chunk(@mutable st);
    let mid: u64 = midpoint_mutable_upper(@mutable st);
    transition (s1 == 18446744073709551615u64) &&
        (s2 == 18446744073709551615u64) &&
        (s3 == 4294967295u32) &&
        (s4 == 1000000000006u64) &&
        (s5 == 1000000000000u64) &&
        (e1 == 22u64) &&
        (mid == 36u64) {
        true -> 42,
        _ -> 1
    }
}
"""
    pos_pkt = encode([("app", 0)], [], [(0, pos_src)], 0, b"main", paths=["main.omg"])[0]

    def neg_case(name, code, status, needle):
        pkt, _, _, rows = encode([("app", 0)], [], [(0, code)], 0, b"main", paths=["main.omg"])
        return (name, pkt, (status, rows[0][1] + code.index(needle)))

    neg_cases = [
        neg_case(
            "wide-sum-ceiling-unguarded-call-refused",
            b"machine do_add(a: u64, b: u64) -> u64 requires a <= 18446744073709551615u64 - b { a + b }\nmachine bad(a: u64, b: u64) -> u64 { do_add(a, b) }\nmachine main() -> u8 { transition bad(1u64, 2u64) == 3u64 { true -> 42, _ -> 1 } }\n",
            2,
            b"do_add(a, b)",
        ),
        neg_case(
            "wide-sum-ceiling-looser-bound-refused",
            b"machine need(a: u64, b: u64) -> u64 requires a + b <= 18446744073709551614u64 { a + b }\nmachine bad(a: u64, b: u64) -> u64 requires a <= 18446744073709551615u64 - b { need(a, b) }\nmachine main() -> u8 { transition bad(1u64, 2u64) == 3u64 { true -> 42, _ -> 1 } }\n",
            2,
            b"need(a, b)",
        ),
        neg_case(
            "wide-sum-ceiling-u64-max-plus-one-refused",
            b"machine bad(a: u64, b: u64) -> u64 requires a <= 18446744073709551615u64 - b { (a + b) + 1u64 }\nmachine main() -> u8 { transition bad(1u64, 2u64) == 4u64 { true -> 42, _ -> 1 } }\n",
            2,
            b"+ 1u64",
        ),
        neg_case(
            "mutable-midpoint-mutable-lower-refused",
            b"data S [copy] { next_index: u64; item_count: u64; }\nmachine bad(state: @mutable S) -> u64 {\n    match state.next_index < state.item_count {\n        true -> {\n            let rem: u64 = state.item_count - state.next_index;\n            state.next_index = 18446744073709551615u64;\n            state.next_index + rem\n        },\n        _ -> 0u64\n    }\n}\nmachine main() -> u8 { mutable s: S = S { next_index: 1u64, item_count: 5u64 }; transition bad(@mutable s) == 5u64 { true -> 42, _ -> 1 } }\n",
            2,
            b"+ rem",
        ),
        neg_case(
            "mutable-midpoint-mutated-upper-as-live-bound-refused",
            b"data S [copy] { next_index: u64; item_count: u64; step: u64; }\nmachine need_le(a: u64, b: u64) -> u64 requires a <= b { a }\nmachine bad(state: @mutable S) -> u64 {\n    let start_index: u64 = state.next_index;\n    match start_index < state.item_count {\n        true -> {\n            let rem: u64 = state.item_count - start_index;\n            let take: u64 = match state.step < rem { true -> state.step, _ -> rem };\n            state.item_count = 0u64;\n            need_le(start_index + take, state.item_count)\n        },\n        _ -> 0u64\n    }\n}\nmachine main() -> u8 { mutable s: S = S { next_index: 1u64, item_count: 5u64, step: 2u64 }; transition bad(@mutable s) == 3u64 { true -> 42, _ -> 1 } }\n",
            2,
            b"need_le(start_index + take, state.item_count)",
        ),
        neg_case(
            "mutable-midpoint-unbounded-match-arm-refused",
            b"data S [copy] { next_index: u64; item_count: u64; step: u64; }\nmachine bad(state: @mutable S) -> u64 {\n    let start_index: u64 = state.next_index;\n    match start_index < state.item_count {\n        true -> {\n            let rem: u64 = state.item_count - start_index;\n            let take: u64 = match state.step < rem { true -> state.step, _ -> state.step };\n            start_index + take\n        },\n        _ -> 0u64\n    }\n}\nmachine main() -> u8 { mutable s: S = S { next_index: 1u64, item_count: 5u64, step: 2u64 }; transition bad(@mutable s) == 3u64 { true -> 42, _ -> 1 } }\n",
            2,
            b"+ take",
        ),
    ]

    return (
        [("wide-sum-ceiling-and-mutable-midpoint", pos_pkt, 42)],
        neg_cases,
    )


def saturating_ops_diff_ceiling_sub_monotone_and_field_slice_cases():
    pos_src = rb"""
const CAP: u64 = 64u64;

data ScanOut [copy] { end: u64; }

machine need_le_64(x: u64) -> u64 requires x <= 64u64 { x }
machine need_le(a: u64, b: u64) -> u64 requires a <= b { b - a }
machine need_lt(a: u64, b: u64) -> u64 requires a < b { b - a }

machine diff_cap(lo: u64, hi: u64) -> u64
    requires lo <= hi, hi - lo <= CAP
{
    let len: u64 = hi - lo;
    need_le_64(len)
}

machine diff_strict(lo: u64, hi: u64) -> u64
    requires lo <= hi, hi - lo < 65u64
{
    diff_cap(lo, hi)
}

machine diff_guarded(lo: u64, hi: u64) -> u64
    requires lo <= hi
{
    match hi - lo <= 64u64 {
        true -> {
            let len: u64 = hi - lo;
            need_le_64(len)
        },
        false -> 0u64
    }
}

machine sub_mono(a: u64, b: u64, k: u64) -> u64
    requires k <= a, a < b
{
    let d1: u64 = a - k;
    let d2: u64 = b - k;
    let r1: u64 = need_le(d1, d2);
    let r2: u64 = need_lt(d1, d2);
    r1 +| r2
}

machine scan_to(lim: u64) -> ScanOut
    ensures result.end <= lim
{
    ScanOut { end: lim }
}

machine scan_strict(lim: u64) -> ScanOut
    requires lim >= 1u64
    ensures result.end < lim
{
    ScanOut { end: lim - 1u64 }
}

machine accept_len(s: @[u64], idx: u64) -> u64 requires idx <= s.length { idx }
machine read_at(s: @[u64], idx: u64) -> u64 requires idx < s.length { s[idx] }

machine field_slice_chain(s: @[u64]) -> u64
    requires s.length >= 2u64
{
    let lim: u64 = s.length - 1u64;
    let out1: ScanOut = scan_to(lim);
    let a: u64 = accept_len(s, out1.end);
    let out2: ScanOut = scan_strict(s.length);
    let b: u64 = read_at(s, out2.end);
    a +| b
}

machine main() -> u8 {
    let a8: u8 = 250u8 +| 10u8;
    let b8: u8 = 200u8 +| 10u8;
    let c8: u8 = 5u8 -| 10u8;
    let d8: u8 = 25u8 -| 10u8;
    let a16: u16 = 65530u16 +| 10u16;
    let c16: u16 = 10u16 -| 20u16;
    let a32: u32 = 4294967290u32 +| 10u32;
    let b32: u32 = 100u32 +| 23u32;
    let c32: u32 = 10u32 -| 20u32;
    let a64: u64 = 18446744073709551610u64 +| 10u64;
    let b64: u64 = 9223372036854775808u64 +| 9223372036854775807u64;
    let c64: u64 = 9223372036854775808u64 +| 9223372036854775808u64;
    let d64: u64 = 9223372036854775808u64 -| 1u64;
    let e64: u64 = 100u64 -| 200u64;
    let f64: u64 = match (10u64 +| 5u64) == 15u64 { true -> 1u64, false -> 0u64 };

    let dc1: u64 = diff_strict(100u64, 164u64);
    let dc2: u64 = diff_guarded(100u64, 140u64);
    let sm: u64 = sub_mono(15u64, 20u64, 10u64);
    let arr: [u64; 3] = [10u64, 20u64, 30u64];
    let fs: u64 = field_slice_chain(@arr[..]);

    match (a8 == 255u8) && (b8 == 210u8) && (c8 == 0u8) && (d8 == 15u8) &&
          (a16 == 65535u16) && (c16 == 0u16) &&
          (a32 == 4294967295u32) && (b32 == 123u32) && (c32 == 0u32) &&
          (a64 == 18446744073709551615u64) &&
          (b64 == 18446744073709551615u64) &&
          (c64 == 18446744073709551615u64) &&
          (d64 == 9223372036854775807u64) &&
          (e64 == 0u64) && (f64 == 1u64) &&
          (dc1 == 64u64) && (dc2 == 40u64) && (sm == 10u64) && (fs == 32u64) {
        true -> 42u8,
        false -> 1u8
    }
}
"""
    pos_pkt = encode([("app", 0)], [], [(0, pos_src)], 0, b"main", paths=["main.omg"])[0]

    def neg_case(name, code, status, needle):
        pkt, _, _, rows = encode([("app", 0)], [], [(0, code)], 0, b"main", paths=["main.omg"])
        return (name, pkt, (status, rows[0][1] + code.index(needle)))

    neg_cases = [
        neg_case(
            "saturating-signed-carrier-refused",
            rb"""
machine bad(a: i32, b: i32) -> i32 { a +| b }
machine main() -> u8 { _ = bad(1i32, 2i32); 0 }
""",
            2,
            b"+|",
        ),
        neg_case(
            "saturating-multiply-refused",
            rb"""
machine bad(a: u64, b: u64) -> u64 { a *| b }
machine main() -> u8 { _ = bad(1u64, 2u64); 0 }
""",
            2,
            b"*|",
        ),
        neg_case(
            "diff-const-entry-too-wide-refused",
            rb"""
machine callee(lo: u64, hi: u64) -> u64 requires lo <= hi, hi - lo <= 64u64 { hi - lo }
machine bad(lo: u64, hi: u64) -> u64 requires lo <= hi, hi - lo <= 65u64 { callee(lo, hi) }
machine main() -> u8 { _ = bad(0u64, 65u64); 0 }
""",
            2,
            b"callee(lo, hi)",
        ),
        neg_case(
            "diff-const-entry-missing-order-refused",
            rb"""
machine callee(lo: u64, hi: u64) -> u64 requires lo <= hi, hi - lo <= 64u64 { hi - lo }
machine bad(lo: u64, hi: u64) -> u64 requires hi <= 64u64 { callee(lo, hi) }
machine main() -> u8 { _ = bad(10u64, 5u64); 0 }
""",
            2,
            b"callee(lo, hi)",
        ),
        neg_case(
            "diff-const-guard-too-wide-refused",
            rb"""
machine need_le_64(x: u64) -> u64 requires x <= 64u64 { x }
machine bad(lo: u64, hi: u64) -> u64 requires lo <= hi {
    match hi - lo <= 65u64 {
        true -> { let d: u64 = hi - lo; need_le_64(d) },
        false -> 0u64
    }
}
machine main() -> u8 { _ = bad(0u64, 65u64); 0 }
""",
            2,
            b"need_le_64(d)",
        ),
        neg_case(
            "sub-monotone-different-subtrahend-refused",
            rb"""
machine need_le(a: u64, b: u64) -> u64 requires a <= b { b - a }
machine bad(a: u64, b: u64, k1: u64, k2: u64) -> u64
    requires k1 <= a, k2 <= b, a <= b
{
    let d1: u64 = a - k1;
    let d2: u64 = b - k2;
    need_le(d1, d2)
}
machine main() -> u8 { _ = bad(10u64, 12u64, 0u64, 5u64); 0 }
""",
            2,
            b"need_le(d1, d2)",
        ),
        neg_case(
            "sub-monotone-mutated-subtrahend-refused",
            rb"""
machine need_le(a: u64, b: u64) -> u64 requires a <= b { b - a }
machine bad(a: u64, b: u64) -> u64 requires 5u64 <= a, a <= b {
    mutable k: u64 = 1u64;
    let d1: u64 = match k <= a { true -> a - k, false -> 0u64 };
    k = 5u64;
    let d2: u64 = match k <= b { true -> b - k, false -> 0u64 };
    need_le(d1, d2)
}
machine main() -> u8 { _ = bad(10u64, 12u64); 0 }
""",
            2,
            b"need_le(d1, d2)",
        ),
        neg_case(
            "result-field-slice-bound-mutated-arg-refused",
            rb"""
data ScanOut [copy] { end: u64; }
machine scan_to(lim: u64) -> ScanOut ensures result.end <= lim { ScanOut { end: lim } }
machine accept_len(s: @[u64], idx: u64) -> u64 requires idx <= s.length { idx }
machine bad(s: @[u64]) -> u64 requires s.length >= 1u64 {
    mutable lim: u64 = 100u64;
    let out: ScanOut = scan_to(lim);
    lim = 0u64;
    accept_len(s, out.end)
}
machine main() -> u8 { let a: [u64; 2] = [1u64, 2u64]; _ = bad(@a[..]); 0 }
""",
            2,
            b"accept_len(s, out.end)",
        ),
    ]

    return (
        [("saturating-ops-diff-ceiling-sub-monotone-and-field-slice", pos_pkt, 42)],
        neg_cases,
    )


def slice_ceiling_order_upper_nested_result_field_and_clamped_match_cases():
    pos_src = rb"""
data Inner [copy] { pos: u64; }
data Outer [copy] { inner: Inner; tag: u64; }

machine low_bits(x: u64) -> u64
    ensures result < 64u64
{
    x & 63u64
}

machine inner_scale(masks: @[u64], idx: u64) -> u64
    requires idx < masks.length, masks.length <= 288230376151711743u64
{
    let b: u64 = low_bits(masks[idx]);
    idx * 64u64 + b
}

machine forward_scale(masks: @[u64], next_idx: u64) -> u64
    requires next_idx <= masks.length, next_idx > 0u64, masks.length <= 288230376151711743u64
{
    let b: u64 = low_bits(masks[next_idx - 1u64]);
    let prev: u64 = (next_idx - 1u64) * 64u64 + b;
    let direct: u64 = inner_scale(masks, next_idx - 1u64);
    prev ^ direct ^ prev
}

machine init_inner(masks: @[u64]) -> Inner
    ensures result.pos <= masks.length
{
    Inner { pos: 0u64 }
}

machine step_outer(masks: @[u64], cur: Inner) -> Outer
    requires cur.pos <= masks.length, masks.length <= 288230376151711743u64
    ensures result.inner.pos <= masks.length
{
    match cur.pos < masks.length {
        true -> Outer { inner: Inner { pos: cur.pos + 1u64 }, tag: masks[cur.pos] },
        false -> Outer { inner: cur, tag: 0u64 }
    }
}

machine step_forward(masks: @[u64], cur: Inner) -> Outer
    requires cur.pos <= masks.length, masks.length <= 288230376151711743u64
    ensures result.inner.pos <= masks.length
{
    step_outer(masks, cur)
}

machine accept_both(src: @[u64], dst: @[u64], n: u64) -> u64
    requires n <= src.length, n <= dst.length
{ n }

machine clamped_two_slices(src: @[u64], dst: @[u64], want: u64) -> u64 {
    let sc: u64 = src.length;
    let c1: u64 = match want <= sc { true -> want, false -> sc };
    let c2: u64 = match c1 <= dst.length { true -> c1, false -> dst.length };
    accept_both(src, dst, c2)
}

machine main() -> u8 {
    let m: [u64; 3] = [5u64, 7u64, 9u64];
    let d: [u64; 2] = [1u64, 2u64];
    let r1: u64 = forward_scale(@m[..], 2u64);
    let c0: Inner = init_inner(@m[..]);
    let o1: Outer = step_forward(@m[..], c0);
    let o2: Outer = step_forward(@m[..], o1.inner);
    let c: u64 = clamped_two_slices(@m[..], @d[..], 10u64);
    match (r1 == 71u64) && (o1.tag == 5u64) && (o2.tag == 7u64) && (o2.inner.pos == 2u64) && (c == 2u64) {
        true -> 42u8,
        false -> 1u8
    }
}
"""
    pos_pkt = encode([("app", 0)], [], [(0, pos_src)], 0, b"main", paths=["main.omg"])[0]

    def neg_case(name, code, status, needle):
        pkt, _, _, rows = encode([("app", 0)], [], [(0, code)], 0, b"main", paths=["main.omg"])
        return (name, pkt, (status, rows[0][1] + code.index(needle)))

    neg_cases = [
        neg_case(
            "slice-ceiling-too-wide-forward-refused",
            rb"""
machine callee(masks: @[u64]) -> u64 requires masks.length <= 288230376151711743u64 { masks.length }
machine bad(masks: @[u64]) -> u64 requires masks.length <= 288230376151711744u64 { callee(masks) }
machine main() -> u8 { let a: [u64; 1] = [0u64]; _ = bad(@a[..]); 0 }
""",
            2,
            b"callee(masks)",
        ),
        neg_case(
            "slice-ceiling-fixed-array-too-long-refused",
            rb"""
machine callee(masks: @[u64]) -> u64 requires masks.length <= 2u64 { masks.length }
machine main() -> u8 { let a: [u64; 3] = [0u64, 1u64, 2u64]; _ = callee(@a[..]); 0 }
""",
            2,
            b"callee(@a[..])",
        ),
        neg_case(
            "order-ceiling-non-strict-mul-overflow-refused",
            rb"""
machine bad(masks: @[u64], idx: u64) -> u64
    requires idx <= masks.length, masks.length <= 288230376151711743u64
{
    idx * 64u64 + 64u64
}
machine main() -> u8 { let a: [u64; 1] = [0u64]; _ = bad(@a[..], 0u64); 0 }
""",
            2,
            b"+ 64u64",
        ),
        neg_case(
            "nested-result-field-unproven-exit-refused",
            rb"""
data Inner [copy] { pos: u64; }
data Outer [copy] { inner: Inner; }
machine bad(masks: @[u64], x: u64) -> Outer
    ensures result.inner.pos <= masks.length
{
    Outer { inner: Inner { pos: x } }
}
machine main() -> u8 { let a: [u64; 1] = [0u64]; _ = bad(@a[..], 5u64); 0 }
""",
            2,
            b"ensures result.inner.pos",
        ),
        neg_case(
            "nested-result-field-shorter-slice-chain-refused",
            rb"""
data Inner [copy] { pos: u64; }
data Outer [copy] { inner: Inner; }
machine init_inner(masks: @[u64]) -> Inner ensures result.pos <= masks.length { Inner { pos: 0u64 } }
machine step(masks: @[u64], cur: Inner) -> Outer
    requires cur.pos <= masks.length
    ensures result.inner.pos <= masks.length
{
    Outer { inner: cur }
}
machine main() -> u8 {
    let big: [u64; 4] = [0u64, 1u64, 2u64, 3u64];
    let small: [u64; 2] = [0u64, 1u64];
    let c0: Inner = init_inner(@big[..]);
    let o1: Outer = step(@big[..], c0);
    let o2: Outer = step(@small[..], o1.inner);
    0
}
""",
            2,
            b"step(@small[..], o1.inner)",
        ),
        neg_case(
            "nested-result-field-mutable-holder-refused",
            rb"""
data Inner [copy] { pos: u64; }
data Outer [copy] { inner: Inner; }
machine init_inner(masks: @[u64]) -> Inner ensures result.pos <= masks.length { Inner { pos: 0u64 } }
machine step(masks: @[u64], cur: Inner) -> Outer
    requires cur.pos <= masks.length
    ensures result.inner.pos <= masks.length
{
    Outer { inner: cur }
}
machine main() -> u8 {
    let a: [u64; 2] = [0u64, 1u64];
    let c0: Inner = init_inner(@a[..]);
    mutable o1: Outer = step(@a[..], c0);
    o1 = Outer { inner: Inner { pos: 99u64 } };
    let o2: Outer = step(@a[..], o1.inner);
    0
}
""",
            2,
            b"step(@a[..], o1.inner)",
        ),
        neg_case(
            "clamped-match-weak-arm-slice-refused",
            rb"""
machine accept_both(src: @[u64], dst: @[u64], n: u64) -> u64
    requires n <= src.length, n <= dst.length
{ n }
machine bad(src: @[u64], dst: @[u64], want: u64, other: u64) -> u64 {
    let c1: u64 = match want <= src.length { true -> want, false -> other };
    let c2: u64 = match c1 <= dst.length { true -> c1, false -> dst.length };
    accept_both(src, dst, c2)
}
machine main() -> u8 { let a: [u64; 2] = [1u64, 2u64]; let b: [u64; 2] = [1u64, 2u64]; _ = bad(@a[..], @b[..], 9u64, 9u64); 0 }
""",
            2,
            b"accept_both(src, dst, c2)",
        ),
    ]

    return (
        [("slice-ceiling-order-upper-nested-result-field-and-clamped-match", pos_pkt, 42)],
        neg_cases,
    )


def copy_sum_slices_weighted_rank_guard_aliases_and_sum_ceiling_cases():
    from compiler_cases import application_packet

    pos_sum_src = rb"""
data Role [copy] {
    case Alpha;
    case Beta;
    case Gamma;
}
data Payload [copy] {
    case Empty;
    case Num(v: u32);
}
machine read_role(s: @[Role], idx: u64) -> u8 {
    match idx < s.length {
        true -> match s[idx] {
            Role::Alpha -> 1u8,
            Role::Beta -> 2u8,
            Role::Gamma -> 3u8
        },
        false -> 0u8
    }
}
machine write_role(s: @mutable [Role], idx: u64, r: Role) {
    match idx < s.length {
        true -> { s[idx] = r; },
        false -> {}
    }
}
machine sum_payloads(s: @[Payload], idx: u64, acc: u32) -> u32
    requires idx <= s.length && acc <= 1000u32
    terminates by s.length - idx
{
    match idx < s.length {
        false -> acc,
        true -> {
            let p: Payload = s[idx];
            let add: u32 = match p {
                Payload::Empty -> 1u32,
                Payload::Num { v as val } -> match val <= 50u32 { true -> val, false -> 0u32 }
            };
            match acc <= 950u32 && add <= 50u32 {
                true -> sum_payloads(s, idx + 1u64, acc + add),
                false -> acc
            }
        }
    }
}
machine main() -> u8 {
    mutable roles: [Role; 3];
    write_role(@mutable roles[..], 1u64, Role::Beta);
    write_role(@mutable roles[..], 2u64, Role::Gamma);
    let r0: u8 = read_role(@roles[..], 0u64);
    let r1: u8 = read_role(@roles[..], 1u64);
    let r2: u8 = read_role(@roles[..], 2u64);
    mutable ps: [Payload; 3];
    ps[1u64] = Payload::Num { v: 20u32 };
    ps[2u64] = Payload::Num { v: 15u32 };
    let total: u32 = sum_payloads(@ps[..], 0u64, 0u32);
    match r0 == 1u8 && r1 == 2u8 && r2 == 3u8 && total == 36u32 {
        true -> 42u8,
        false -> 7u8
    }
}
"""
    pos_guards_src = rb"""
machine step_sum(d: u32, r: u32) -> u32
    requires d <= 128u32 && r <= 128u32 && d + r <= 128u32
    terminates by r
{
    match r == 0u32 {
        true -> d,
        false -> step_sum(d + 1u32, r - 1u32)
    }
}
machine scan_neq(stack: @[u32], cursor: u64, len: u64, target: u32) -> bool
    requires len <= stack.length && cursor <= len
    terminates by len - cursor
{
    transition cursor == len {
        true -> false,
        false -> {
            transition stack[cursor] == target {
                true -> true,
                false -> scan_neq(stack, cursor + 1u64, len, target)
            }
        }
    }
}
machine second_byte(bytes: @[u8]) -> u8 {
    transition bytes.length == 0u64 {
        true -> 0u8,
        false -> {
            transition bytes.length == 1u64 {
                true -> bytes[0u64],
                false -> bytes[1u64]
            }
        }
    }
}
machine write_first_alias(work: @mutable [u32], v: u32) -> u32 {
    let cap: u64 = work.length;
    transition cap == 0u64 {
        true -> 0u32,
        false -> {
            work[0u64] = v;
            work[0u64]
        }
    }
}
machine drain_weighted(work: @mutable [u32], depth: u64, rem: u64, acc: u64) -> u64
    requires work.length <= 1048576u64
    requires depth <= work.length
    requires rem <= 16u64
    requires acc <= 1000u64
    terminates by 1048577u64 * rem + depth
{
    transition depth == 0u64 {
        true -> acc,
        false -> {
            let pop: u64 = depth - 1u64;
            let v: u32 = work[pop];
            transition rem > 0u64 && v == 9u32 && depth <= work.length && acc < 1000u64 {
                true -> {
                    work[pop] = 1u32;
                    drain_weighted(work, depth, rem - 1u64, acc + 1u64)
                },
                false -> {
                    transition acc < 1000u64 {
                        true -> drain_weighted(work, pop, rem, acc + 1u64),
                        false -> acc
                    }
                }
            }
        }
    }
}
machine main() -> u8 {
    let s1: u32 = step_sum(10u32, 5u32);
    mutable st: [u32; 4];
    st[0u64] = 9u32;
    st[1u64] = 77u32;
    let found: bool = scan_neq(@st[..], 0u64, 2u64, 77u32);
    let b: u8 = second_byte("XY");
    mutable w: [u32; 2];
    let w0: u32 = write_first_alias(@mutable w[..], 9u32);
    let dr: u64 = drain_weighted(@mutable w[..], 1u64, 2u64, 0u64);
    match s1 == 15u32 && found && b == 89u8 && w0 == 9u32 && dr == 2u64 {
        true -> 42u8,
        false -> 9u8
    }
}
"""

    def neg_case(name, src, status, needle):
        pkt = application_packet(src.decode())
        return (name, pkt, (status, 7 + src.index(needle)))

    neg_cases = [
        neg_case(
            "affine-sum-slice-refused",
            rb"data A { case X; case Y; }" + b"\n"
            + rb"machine f(s: @[A], i: u64) -> A { match i < s.length { true -> s[i], false -> A::X } }" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"s[i]",
        ),
        neg_case(
            "mutable-slice-length-alias-refused",
            rb"machine f(s: @mutable [u32]) -> u32 { mutable n: u64 = s.length; n = 1u64; transition n == 0u64 { true -> 0u32, false -> { s[0u64] = 1u32; s[0u64] } } }" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"s[0u64] = 1u32",
        ),
        neg_case(
            "missing-neq-chain-index-refused",
            rb"machine f(s: @[u32], c: u64, len: u64, x: u64) -> u32 requires len <= s.length && c <= len { transition x == len { true -> 0u32, false -> s[c] } }" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"s[c]",
        ),
        neg_case(
            "missing-second-exclusion-slice-refused",
            rb"machine f(s: @[u8]) -> u8 { transition s.length == 0u64 { true -> 0u8, false -> s[1u64] } }" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"s[1u64]",
        ),
        neg_case(
            "sum-ceiling-without-peer-positive-refused",
            rb"machine g(x: u32) -> u32 requires x <= 128u32 { x }" + b"\n"
            + rb"machine f(d: u32, r: u32) -> u32 requires d <= 128u32 && r <= 128u32 && d + r <= 128u32 { g(d + 1u32) }" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"g(d + 1u32)",
        ),
        neg_case(
            "weighted-rank-large-b-exceeds-weight-refused",
            rb"machine f(w: @mutable [u32], d: u64, r: u64) -> u64 requires w.length <= 1048577u64 && d <= w.length && r <= 16u64 terminates by 1048577u64 * r + d { transition d == 0u64 { true -> 0u64, false -> f(w, d - 1u64, r) } }" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            1,
            b"machine f(",
        ),
        neg_case(
            "weighted-rank-large-u16-overflow-refused",
            rb"machine f(a: u16, b: u16) -> u16 requires a <= 10u16 && b <= 10u16 terminates by 1048577u16 * a + b { transition b == 0u16 { true -> 0u16, false -> f(a, b - 1u16) } }" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"terminates by",
        ),
        neg_case(
            "weighted-rank-u16-exact-max-overflow-refused",
            rb"machine f(a: u16, b: u16) -> u16 requires a <= 10u16 && b <= 10u16 terminates by 65535u16 * a + b { transition b == 0u16 { true -> 0u16, false -> f(a, b - 1u16) } }" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            1,
            b"machine f(",
        ),
    ]

    return (
        [
            ("copy-sum-slices-and-arrays", application_packet(pos_sum_src.decode()), 42),
            ("weighted-rank-guard-aliases-neq-chain-and-sum-ceiling", application_packet(pos_guards_src.decode()), 42),
        ],
        neg_cases,
    )


def full_subrange_reborrow_case_match_joined_lower_and_i64_min_cases():
    from compiler_cases import application_packet

    pos_src = rb"""
data StepKind [copy] {
    case Keep;
    case Bump;
}
machine id_step(k: StepKind) -> StepKind { k }
machine decode_arm_body(k: StepKind) -> u8 {
    match k {
        StepKind::Keep -> {
            let copy_k: StepKind = id_step(k);
            match copy_k {
                StepKind::Keep -> 11u8,
                StepKind::Bump -> 22u8
            }
        },
        StepKind::Bump -> 33u8
    }
}
machine slice_check(s: @[u32], limit: u64) -> u32
    requires limit <= s.length && limit > 0u64
{
    s[limit - 1u64]
}
machine reborrow_call(keys: @mutable [u32], count: u64) -> u32 {
    let limit: u64 = match count <= keys.length {
        true -> count,
        false -> keys.length
    };
    transition limit == 0u64 {
        true -> 0u32,
        false -> slice_check(@keys[..], limit)
    }
}
machine count_bumps(kinds: @[StepKind], idx: u64, acc: u64) -> u64
    requires idx <= kinds.length && acc <= idx
    ensures result <= kinds.length
    terminates by kinds.length - idx
{
    match idx >= kinds.length {
        true -> acc,
        false -> {
            let k: StepKind = kinds[idx];
            let next_acc: u64 = match k {
                StepKind::Keep -> acc,
                StepKind::Bump -> acc + 1u64
            };
            count_bumps(kinds, idx + 1u64, next_acc)
        }
    }
}
machine joined_step(buf: @mutable [u32], start: u64, cur: u64, flag: bool, rem: u64) -> u64
    requires start <= cur
    ensures result >= cur
    terminates by rem
{
    transition rem == 0u64 {
        true -> cur,
        false -> {
            let next_cur: u64 = match cur < buf.length {
                false -> cur,
                true -> match flag {
                    false -> cur,
                    true -> {
                        buf[cur] = 7u32;
                        cur + 1u64
                    }
                }
            };
            joined_step(buf, start, next_cur, false, rem - 1u64)
        }
    }
}
data SpanRange [copy] {
    start: u64;
    end: u64;
}
machine span_tail_len(s: @[u8], r: SpanRange) -> u64 {
    transition r.start <= r.end && r.end <= s.length {
        true -> s.length - r.start,
        false -> 0u64
    }
}
machine check_i64_min(x: i64, sub: i64) -> bool {
    let min_i64: i64 = -9223372036854775807i64 - 1i64;
    let next_up: i64 = min_i64 - (-1i64);
    let shifted: i64 = match sub <= 0i64 {
        true -> min_i64 - sub,
        false -> 0i64
    };
    next_up == x && shifted == min_i64
}
machine main() -> u8 {
    mutable keys: [u32; 3];
    keys[2u64] = 19u32;
    let last: u32 = reborrow_call(@mutable keys[..], 5u64);
    mutable ks: [StepKind; 3];
    ks[0u64] = StepKind::Keep;
    ks[1u64] = StepKind::Bump;
    ks[2u64] = StepKind::Bump;
    let bumps: u64 = count_bumps(@ks[..], 0u64, 0u64);
    let arm_v: u8 = decode_arm_body(StepKind::Keep);
    mutable buf: [u32; 2];
    let after: u64 = joined_step(@mutable buf[..], 0u64, 0u64, true, 1u64);
    let min_ok: bool = check_i64_min(-9223372036854775807i64, 0i64);
    let tail: u64 = span_tail_len("abcdef", SpanRange { start: 2u64, end: 5u64 });
    match last == 19u32 && bumps == 2u64 && arm_v == 11u8 && after == 1u64 && buf[0u64] == 7u32 && min_ok && tail == 4u64 {
        true -> 42u8,
        false -> 7u8
    }
}
"""

    def neg_case(name, src, status, needle):
        pkt = application_packet(src.decode())
        return (name, pkt, (status, 7 + src.index(needle)))

    neg_cases = [
        neg_case(
            "subrange-nonzero-start-length-refused",
            rb"machine g(s: @[u32], n: u64) -> u64 requires n <= s.length { n }" + b"\n"
            + rb"machine f(k: @mutable [u32], n: u64) -> u64 requires n <= k.length && k.length >= 1u64 { g(@k[1u64..], n) }" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"g(@k[1u64..], n)",
        ),
        neg_case(
            "joined-match-lower-weak-arm-refused",
            rb"machine g(a: u64, b: u64) -> u64 requires a <= b { b }" + b"\n"
            + rb"machine f(buf: @mutable [u32], start: u64, cur: u64, flag: bool) -> u64 requires start <= cur && cur > 0u64 && buf.length > 0u64 {" + b"\n"
            + rb"    let next_cur: u64 = match flag { true -> { buf[0u64] = 1u32; cur - 1u64 }, false -> cur };" + b"\n"
            + rb"    g(start, next_cur)" + b"\n"
            + rb"}" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"g(start, next_cur)",
        ),
        neg_case(
            "case-match-upper-weak-arm-refused",
            rb"data K [copy] { case A; case B; }" + b"\n"
            + rb"machine g(a: u64, b: u64) -> u64 requires a <= b { a }" + b"\n"
            + rb"machine f(k: K, idx: u64, acc: u64) -> u64 requires idx <= 100u64 && acc <= idx {" + b"\n"
            + rb"    let next: u64 = match k { K::A -> acc, K::B -> acc + 2u64 };" + b"\n"
            + rb"    g(next, idx + 1u64)" + b"\n"
            + rb"}" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"g(next, idx + 1u64)",
        ),
        neg_case(
            "i64-min-sub-one-underflow-refused",
            rb"machine f() -> i64 { let m: i64 = -9223372036854775807i64 - 1i64; m - 1i64 }" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"- 1i64 }",
        ),
        neg_case(
            "i64-min-sub-positive-guard-refused",
            rb"machine f(r: i64) -> i64 { let m: i64 = -9223372036854775807i64 - 1i64; match r <= 1i64 { true -> m - r, false -> 0i64 } }" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"- r, false",
        ),
        neg_case(
            "transitive-mutable-record-field-slice-sub-refused",
            rb"data R [copy] { start: u64; end: u64; }" + b"\n"
            + rb"machine f(s: @[u8], init_start: u64) -> u64 {" + b"\n"
            + rb"    mutable r: R = R { start: init_start, end: 0u64 };" + b"\n"
            + rb"    transition r.end <= s.length {" + b"\n"
            + rb"        true -> {" + b"\n"
            + rb"            r.end = 100u64;" + b"\n"
            + rb"            transition r.start <= r.end { true -> s.length - r.start, false -> 0u64 }" + b"\n"
            + rb"        }," + b"\n"
            + rb"        false -> 0u64" + b"\n"
            + rb"    }" + b"\n"
            + rb"}" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"- r.start",
        ),
    ]

    mut_case_arm_src = (
        rb"data K [copy] { case A; case B; }" + b"\n"
        + rb"machine bump(s: @mutable [u32]) -> u32 { match s.length > 0u64 { true -> { s[0u64] = 1u32; 1u32 }, false -> 0u32 } }" + b"\n"
        + rb"machine f(k: K, s: @mutable [u32]) -> u32 { match k { K::A -> { let v: u32 = bump(s); v }, K::B -> 0u32 } }" + b"\n"
        + rb"machine main() -> u8 { mutable arr: [u32; 2] = [0u32, 0u32]; match f(K::A, @mutable arr[..]) == 1u32 && arr[0u64] == 1u32 { true -> 42u8, false -> 1u8 } }"
    )

    return (
        [
            ("full-subrange-reborrow-case-match-joined-lower-and-i64-min", application_packet(pos_src.decode()), 42),
            ("case-arm-body-mutating-call", application_packet(mut_case_arm_src.decode()), 42),
        ],
        neg_cases,
    )


def slice_local_floor_i64_min_add_diff_pair_and_result_sum_eq_cases():
    from compiler_cases import application_packet

    pos_src = rb"""
machine local_floor_head(keys: @mutable [u32], count: u64) -> u32 {
    let limit: u64 = match count <= keys.length {
        true -> count,
        false -> keys.length
    };
    transition limit <= 1u64 {
        true -> 0u32,
        false -> keys[0u64]
    }
}
machine param_floor_head(keys: @[u32], limit: u64) -> u32
    requires limit <= keys.length
{
    transition limit <= 1u64 {
        true -> 0u32,
        false -> keys[0u64]
    }
}
machine safe_add_nonpos(left: i64, right: i64) -> i64 {
    let min_i64: i64 = -9223372036854775807i64 - 1i64;
    match right > 0i64 {
        true -> 0i64,
        false -> match left >= min_i64 - right {
            true -> left + right,
            false -> 0i64
        }
    }
}
machine merge_steps(a: @[u8], d_idx: u64, d_len: u64, b: @[u8], r_idx: u64, r_len: u64) -> u64
    requires d_idx <= d_len && d_len <= a.length && d_len <= 64u64
    requires r_idx <= r_len && r_len <= b.length && r_len <= 64u64
    terminates by d_len - d_idx + (r_len - r_idx)
{
    transition d_idx < d_len && r_idx < r_len {
        true -> match a[d_idx] == b[r_idx] {
            true -> merge_steps(a, d_idx + 1u64, d_len, b, r_idx + 1u64, r_len),
            false -> match a[d_idx] < b[r_idx] {
                true -> merge_steps(a, d_idx + 1u64, d_len, b, r_idx, r_len),
                false -> merge_steps(a, d_idx, d_len, b, r_idx + 1u64, r_len)
            }
        },
        false -> (d_len - d_idx) + (r_len - r_idx)
    }
}
machine append_step(dst: @mutable [u64], add: @[u64], base: u64, idx: u64) -> u64
    requires base <= dst.length && add.length <= dst.length - base && idx <= add.length
    ensures result == base + add.length
    terminates by add.length - idx
{
    match idx >= add.length {
        true -> base + add.length,
        false -> {
            dst[base + idx] = add[idx];
            append_step(dst, add, base, idx + 1u64)
        }
    }
}
machine append_wrap(dst: @mutable [u64], base: u64, add: @[u64]) -> u64
    requires base <= dst.length && add.length <= dst.length - base
    ensures result == base + add.length
{
    append_step(dst, add, base, 0u64)
}
machine main() -> u8 {
    mutable keys: [u32; 3];
    keys[0u64] = 17u32;
    let h1: u32 = local_floor_head(@mutable keys[..], 5u64);
    let h2: u32 = param_floor_head(@keys[..], 2u64);
    let min_i64: i64 = -9223372036854775807i64 - 1i64;
    let s1: i64 = safe_add_nonpos(min_i64, 0i64);
    let rem: u64 = merge_steps("ace", 0u64, 3u64, "bcde", 0u64, 4u64);
    mutable dst: [u64; 5];
    let add: [u64; 2] = [10u64, 20u64];
    let n: u64 = append_wrap(@mutable dst[..], 2u64, @add[..]);
    match h1 == 17u32 && h2 == 17u32 && s1 == min_i64 && rem == 0u64 && n == 4u64 && dst[2u64] == 10u64 && dst[3u64] == 20u64 {
        true -> 42u8,
        false -> 7u8
    }
}
"""

    def neg_case(name, src, status, needle):
        pkt = application_packet(src.decode())
        return (name, pkt, (status, 7 + src.index(needle)))

    neg_cases = [
        neg_case(
            "slice-local-floor-sibling-arm-refused",
            rb"machine f(keys: @[u32], flag: bool) -> u32 {" + b"\n"
            + rb"    match flag { true -> { let lim: u64 = keys.length; transition lim > 1u64 { true -> 1u32, false -> 0u32 } }, false -> keys[0u64] }" + b"\n"
            + rb"}" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"keys[0u64]",
        ),
        neg_case(
            "slice-local-floor-mutated-local-refused",
            rb"machine f(keys: @[u32]) -> u32 {" + b"\n"
            + rb"    mutable lim: u64 = 0u64;" + b"\n"
            + rb"    lim = 5u64;" + b"\n"
            + rb"    transition lim > 1u64 { true -> keys[0u64], false -> 0u32 }" + b"\n"
            + rb"}" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"keys[0u64]",
        ),
        neg_case(
            "i64-min-add-positive-right-refused",
            rb"machine f(left: i64, right: i64) -> i64 {" + b"\n"
            + rb"    let m: i64 = -9223372036854775807i64 - 1i64;" + b"\n"
            + rb"    match right > 1i64 { true -> 0i64, false -> match left >= m - right { true -> left + right, false -> 0i64 } }" + b"\n"
            + rb"}" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"- right {",
        ),
        neg_case(
            "diff-pair-rank-no-upper-bound-refused",
            rb"machine f(a: u64, b: u64, c: u64, d: u64) -> u64" + b"\n"
            + rb"    requires a <= b && c <= d" + b"\n"
            + rb"    terminates by b - a + (d - c)" + b"\n"
            + rb"{ match a < b { true -> f(a + 1u64, b, c, d), false -> 0u64 } }" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            1,
            b"machine f(",
        ),
        neg_case(
            "diff-pair-rank-no-progress-refused",
            rb"machine f(a: u64, b: u64, c: u64, d: u64) -> u64" + b"\n"
            + rb"    requires a <= b && b <= 64u64 && c <= d && d <= 64u64" + b"\n"
            + rb"    terminates by b - a + (d - c)" + b"\n"
            + rb"{ match a < b { true -> f(a, b, c, d), false -> 0u64 } }" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"f(a, b, c, d)",
        ),
        neg_case(
            "result-sum-eq-wrong-param-refused",
            rb"machine f(a: u64, b: u64, s: @[u64]) -> u64" + b"\n"
            + rb"    requires a <= 100u64 && b <= 100u64 && s.length <= 100u64" + b"\n"
            + rb"    ensures result == a + s.length" + b"\n"
            + rb"{ b + s.length }" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"ensures result == a + s.length",
        ),
        neg_case(
            "result-sum-eq-wrong-arm-refused",
            rb"machine f(a: u64, s: @[u64], flag: bool) -> u64" + b"\n"
            + rb"    requires a <= 100u64 && s.length <= 100u64" + b"\n"
            + rb"    ensures result == a + s.length" + b"\n"
            + rb"{ match flag { true -> a + s.length, false -> a } }" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"ensures result == a + s.length",
        ),
    ]

    return (
        [("slice-local-floor-i64-min-add-diff-pair-and-result-sum-eq", application_packet(pos_src.decode()), 42)],
        neg_cases,
    )


def cross_depth_guard_call_slice_match_sum_guard_and_midpoint_exit_cases():
    from compiler_cases import application_packet

    pos_src = rb"""
machine eq_len_sum(a: @[u8], b: @[u8]) -> u64
    requires a.length == b.length
{
    a.length
}
machine cross_depth_eq(a: @[u8], b: @[u8], c: @[u8]) -> u64 {
    match b.length != c.length {
        true -> 0u64,
        false -> {
            match a.length != c.length {
                true -> 0u64,
                false -> eq_len_sum(a, b)
            }
        }
    }
}
machine push_item(w: @mutable [u32], n: u64, v: u32) -> u64
    requires n <= w.length
    ensures result <= w.length
{
    match n < w.length {
        true -> { w[n] = v; n + 1u64 },
        false -> n
    }
}
machine accept_len(w: @mutable [u32], n: u64) -> u64
    requires n <= w.length
    ensures result <= w.length
{
    n
}
machine match_call_and_alias(w: @mutable [u32], n: u64, flag: bool) -> u64
    requires n <= w.length
    ensures result <= w.length
{
    let alias_n: u64 = n;
    let first: u64 = accept_len(w, alias_n);
    let next_n: u64 = match flag {
        true -> push_item(w, first, 9u32),
        false -> first
    };
    accept_len(w, next_n)
}
machine is_sorted_adj(arr: @[u8; 8], i: u64, len: u64) -> bool
    requires len <= 8u64 && i <= len
    terminates by len - i
{
    transition i + 1u64 < len {
        true -> {
            let a: u8 = arr[i];
            let b: u8 = arr[i + 1u64];
            transition b < a {
                true -> false,
                _ -> is_sorted_adj(arr, i + 1u64, len)
            }
        },
        _ -> true
    }
}
machine bsearch_lower(arr: @[u8; 8], lo: u64, hi: u64, target: u8) -> u64
    requires lo <= hi && hi <= 8u64
    ensures result >= lo, result <= hi
    terminates by hi - lo
{
    transition lo < hi {
        true -> {
            let mid: u64 = lo + ((hi - lo) / 2u64);
            transition arr[mid] < target {
                true -> {
                    let next_lo: u64 = mid + 1u64;
                    match hi - next_lo < hi - lo {
                        true -> bsearch_lower(arr, next_lo, hi, target),
                        false -> lo
                    }
                },
                _ ->
                    match mid - lo < hi - lo {
                        true -> bsearch_lower(arr, lo, mid, target),
                        false -> lo
                    }
            }
        },
        _ -> lo
    }
}
machine main() -> u8 {
    let s: u64 = cross_depth_eq("abc", "def", "ghi");
    mutable w: [u32; 4];
    let wn: u64 = match_call_and_alias(@mutable w[..], 0u64, true);
    let arr: [u8; 8] = [1u8, 2u8, 4u8, 7u8, 9u8, 12u8, 15u8, 20u8];
    let sorted: bool = is_sorted_adj(@arr, 0u64, 8u64);
    let pos: u64 = bsearch_lower(@arr, 0u64, 8u64, 9u8);
    match s == 3u64 && wn == 1u64 && w[0u64] == 9u32 && sorted && pos == 4u64 {
        true -> 42u8,
        false -> 7u8
    }
}
"""

    def neg_case(name, src, status, needle):
        pkt = application_packet(src.decode())
        return (name, pkt, (status, 7 + src.index(needle)))

    neg_cases = [
        neg_case(
            "cross-depth-mutable-midpoint-refused",
            rb"machine g(a: @[u8], b: @[u8]) -> u64 requires a.length == b.length { a.length }" + b"\n"
            + rb"machine f(a: @[u8], b: @[u8], c: @[u8]) -> u64 {" + b"\n"
            + rb"    mutable mid: u64 = c.length;" + b"\n"
            + rb"    match b.length == mid {" + b"\n"
            + rb"        false -> 0u64," + b"\n"
            + rb"        true -> {" + b"\n"
            + rb"            mid = a.length;" + b"\n"
            + rb"            match a.length == mid { true -> g(a, b), false -> 0u64 }" + b"\n"
            + rb"        }" + b"\n"
            + rb"    }" + b"\n"
            + rb"}" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"g(a, b)",
        ),
        neg_case(
            "call-arm-slice-bound-wrong-slice-refused",
            rb"machine push_item(w: @mutable [u32], n: u64) -> u64 requires n <= w.length ensures result <= w.length { n }" + b"\n"
            + rb"machine need(w: @mutable [u32], n: u64) -> u64 requires n <= w.length { n }" + b"\n"
            + rb"machine f(w: @mutable [u32], other: @mutable [u32], n: u64, m: u64, flag: bool) -> u64 requires n <= w.length && m <= other.length {" + b"\n"
            + rb"    let next_n: u64 = match flag { true -> push_item(other, m), false -> n };" + b"\n"
            + rb"    need(w, next_n)" + b"\n"
            + rb"}" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"need(w, next_n)",
        ),
        neg_case(
            "call-arm-slice-bound-weak-for-strict-refused",
            rb"machine push_item(w: @mutable [u32], n: u64) -> u64 requires n <= w.length ensures result <= w.length { n }" + b"\n"
            + rb"machine f(w: @mutable [u32], n: u64, flag: bool) -> u32 requires n < w.length {" + b"\n"
            + rb"    let next_n: u64 = match flag { true -> push_item(w, n), false -> n };" + b"\n"
            + rb"    w[next_n]" + b"\n"
            + rb"}" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"w[next_n]",
        ),
        neg_case(
            "sum-guard-inclusive-zero-strict-refused",
            rb"machine need_lt(i: u64, len: u64) -> u64 requires i < len { i }" + b"\n"
            + rb"machine f(i: u64, len: u64) -> u64 requires i <= 100u64 {" + b"\n"
            + rb"    transition i + 0u64 <= len { true -> need_lt(i, len), _ -> 0u64 }" + b"\n"
            + rb"}" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"need_lt(i, len)",
        ),
        neg_case(
            "sum-guard-oob-offset-refused",
            rb"machine f(arr: @[u8; 8], i: u64, len: u64) -> u8 requires len <= 8u64 && i <= len {" + b"\n"
            + rb"    transition i + 1u64 < len { true -> arr[i + 2u64], _ -> 0u8 }" + b"\n"
            + rb"}" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"machine f(",
        ),
        neg_case(
            "midpoint-exit-wrong-upper-refused",
            rb"machine f(lo: u64, hi: u64, other: u64) -> u64 requires lo <= other ensures result <= hi {" + b"\n"
            + rb"    lo + ((other - lo) / 2u64)" + b"\n"
            + rb"}" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"ensures result <= hi",
        ),
    ]

    return (
        [("cross-depth-guard-call-slice-match-sum-guard-and-midpoint-exit", application_packet(pos_src.decode()), 42)],
        neg_cases,
    )


def equation_difference_and_general_case_arm_body_cases():
    from compiler_cases import application_packet

    pos_src = rb"""
data Tag [copy] {
    case First;
    case Second;
    case Third;
}

data Verdict [copy] {
    case Yes;
    case No;
    case Maybe;
}

machine probe_masked(
    buckets: @[u64],
    mask: u64,
    idx: u64,
    rem: u64,
    target: u64
) -> u64
    requires buckets.length > 0u64 && mask == buckets.length - 1u64 && idx < buckets.length
    terminates by rem
{
    match rem == 0u64 {
        true -> 99u64,
        false -> {
            match buckets[idx] == target {
                true -> idx,
                false -> {
                    let next: u64 = (idx + 1u64) & mask;
                    probe_masked(buckets, mask, next, rem - 1u64, target)
                }
            }
        }
    }
}

machine find_in_table(buckets: @[u64], target: u64) -> u64 {
    let cap: u64 = buckets.length;
    match cap == 0u64 || (cap & (cap - 1u64)) != 0u64 {
        true -> 99u64,
        false -> {
            let mask: u64 = cap - 1u64;
            let start: u64 = target & mask;
            probe_masked(buckets, mask, start, cap, target)
        }
    }
}

machine nested_case_arm_verdict(tag: Tag, b1: bool, b2: bool) -> Verdict {
    let v: Verdict = match tag {
        Tag::First -> {
            match b1 {
                false -> Verdict::Maybe,
                true -> {
                    match b2 {
                        true -> Verdict::Yes,
                        false -> Verdict::No
                    }
                }
            }
        },
        Tag::Second -> Verdict::No,
        Tag::Third -> Verdict::Maybe
    };
    v
}

machine worklist_case_step(
    tag: Tag,
    flag: bool,
    stack: @mutable [u64],
    sp: u64,
    out: @mutable [u64],
    out_len: u64,
    budget: u64
) -> u64
    requires sp <= stack.length && out_len <= out.length
    ensures result <= out.length
    terminates by budget
{
    match budget == 0u64 || sp == 0u64 {
        true -> out_len,
        false -> {
            let top: u64 = sp - 1u64;
            match tag {
                Tag::First -> {
                    let next_out: u64 = match flag {
                        false -> out_len,
                        true -> {
                            match out_len < out.length {
                                true -> {
                                    out[out_len] = stack[top];
                                    out_len + 1u64
                                },
                                false -> out_len
                            }
                        }
                    };
                    worklist_case_step(Tag::Second, flag, stack, top, out, next_out, budget - 1u64)
                },
                Tag::Second -> {
                    stack[top] = 77u64;
                    let p1: u64 = top + 1u64;
                    let p2: u64 = match p1 < stack.length {
                        true -> {
                            stack[p1] = 88u64;
                            p1 + 1u64
                        },
                        false -> p1
                    };
                    worklist_case_step(Tag::First, true, stack, p2, out, out_len, budget - 1u64)
                },
                Tag::Third -> worklist_case_step(Tag::First, false, stack, top, out, out_len, budget - 1u64)
            }
        }
    }
}

machine unbraced_nested_write(tag: Tag, ok: bool, buf: @mutable [u64], idx: u64) -> u64
    requires idx <= buf.length
    terminates by buf.length - idx
{
    match tag {
        Tag::First ->
            match ok {
                false -> idx,
                true ->
                    match idx < buf.length {
                        false -> idx,
                        true -> {
                            buf[idx] = 55u64;
                            unbraced_nested_write(Tag::Second, ok, buf, idx + 1u64)
                        }
                    }
            },
        Tag::Second -> idx,
        Tag::Third -> idx
    }
}

machine main() -> u8 {
    let table: [u64; 4] = [10u64, 20u64, 30u64, 40u64];
    let slot: u64 = find_in_table(@table[..], 30u64);
    let v: Verdict = nested_case_arm_verdict(Tag::First, true, true);
    let v_ok: bool = match v { Verdict::Yes -> true, _ -> false };
    mutable stack: [u64; 4] = [11u64, 22u64, 0u64, 0u64];
    mutable out: [u64; 4] = [0u64, 0u64, 0u64, 0u64];
    let n: u64 = worklist_case_step(Tag::First, true, @mutable stack[..], 2u64, @mutable out[..], 0u64, 3u64);
    mutable buf: [u64; 2] = [0u64, 0u64];
    let w: u64 = unbraced_nested_write(Tag::First, true, @mutable buf[..], 0u64);
    match slot == 2u64 && v_ok && n == 2u64 && out[0u64] == 22u64 && out[1u64] == 88u64 && w == 1u64 && buf[0u64] == 55u64 {
        true -> 42u8,
        false -> 7u8
    }
}
"""

    def neg_case(name, src, status, needle):
        pkt = application_packet(src.decode())
        return (name, pkt, (status, 7 + src.index(needle)))

    neg_cases = [
        neg_case(
            "eq-diff-zero-step-strict-refused",
            rb"machine f(b: @[u64], mask: u64) -> u64 requires mask == b.length - 0u64 { b[mask] }" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"b[mask]",
        ),
        neg_case(
            "eq-diff-wrong-const-refused",
            rb"machine need(b: @[u64], mask: u64) -> u64 requires b.length > 0u64 && mask == b.length - 1u64 { mask }" + b"\n"
            + rb"machine f(b: @[u64]) -> u64 requires b.length >= 2u64 { need(b, b.length - 2u64) }" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"need(b, b.length - 2u64)",
        ),
        neg_case(
            "eq-diff-wrong-slice-refused",
            rb"machine need(a: @[u64], b: @[u64], mask: u64) -> u64 requires b.length > 0u64 && mask == b.length - 1u64 { mask }" + b"\n"
            + rb"machine f(a: @[u64], b: @[u64]) -> u64 requires a.length > 0u64 && b.length > 0u64 { need(a, b, a.length - 1u64) }" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"need(a, b, a.length - 1u64)",
        ),
        neg_case(
            "eq-diff-noncommutative-refused",
            rb"machine need(a: u64, b: u64, d: u64) -> u64 requires a >= b && d == a - b { d }" + b"\n"
            + rb"machine f(a: u64, b: u64) -> u64 requires a >= b && b >= a { need(a, b, b - a) }" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"need(a, b, b - a)",
        ),
        neg_case(
            "case-arm-volatile-guard-after-write-refused",
            rb"data K [copy] { case A; case B; }" + b"\n"
            + rb"machine f(k: K) -> u64 {" + b"\n"
            + rb"    mutable x: u64 = 10u64;" + b"\n"
            + rb"    let y: u64 = match x > 0u64 {" + b"\n"
            + rb"        true -> match k { K::A -> { x = 0u64; 10u64 / x }, K::B -> 1u64 }," + b"\n"
            + rb"        false -> 0u64" + b"\n"
            + rb"    };" + b"\n"
            + rb"    y" + b"\n"
            + rb"}" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"/ x",
        ),
        neg_case(
            "case-arm-aliasing-call-write-refused",
            rb"data K [copy] { case A; case B; }" + b"\n"
            + rb"machine consume(s: @[u64], v: u64) -> u64 { v }" + b"\n"
            + rb"machine f(k: K) -> u64 {" + b"\n"
            + rb"    mutable a: [u64; 2] = [1u64, 2u64];" + b"\n"
            + rb"    consume(@a[..], match k { K::A -> { a[0u64] = 9u64; 1u64 }, K::B -> 0u64 })" + b"\n"
            + rb"}" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"machine f(",
        ),
        neg_case(
            "case-arm-exit-contract-oob-refused",
            rb"data K [copy] { case A; case B; }" + b"\n"
            + rb"machine f(k: K, out: @[u64]) -> u64 requires out.length < 100u64 ensures result <= out.length {" + b"\n"
            + rb"    match k {" + b"\n"
            + rb"        K::A -> { let n: u64 = out.length + 1u64; n }," + b"\n"
            + rb"        K::B -> out.length" + b"\n"
            + rb"    }" + b"\n"
            + rb"}" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"ensures result <= out.length",
        ),
    ]

    return (
        [("equation-difference-and-general-case-arm-body", application_packet(pos_src.decode()), 42)],
        neg_cases,
    )


def wide_mul_transitive_ceilings_scaled_order_converging_rank_and_bool_exits_cases():
    from compiler_cases import application_packet

    pos_src = rb"""
data State [copy] {
    flag: bool;
    count: u64;
}

data Found [copy] {
    found: bool;
    idx: u64;
}

machine mul_bounded(a: u64, b: u64) -> u64
    requires a <= 1048576u64
    requires b <= 1048576u64
{
    a * b
}

machine double_step(x: u64, p: u64, limit: u64) -> u64
    requires p <= limit
    requires limit <= 1048576u64
    requires x <= p + p
    terminates by limit - p
{
    match p < limit {
        false -> x,
        true -> match x % 2u64 == 0u64 {
            true -> double_step(x, p + 1u64, limit),
            false -> double_step(x + 2u64, p + 1u64, limit)
        }
    }
}

machine large_scale_step(x: u64, cursor: u64, limit: u64) -> u64
    requires cursor <= limit
    requires limit <= 1024u64
    requires x <= cursor * 65536u64
    terminates by limit - cursor
{
    match cursor < limit {
        false -> x + 1u64,
        true -> large_scale_step(x, cursor + 1u64, limit)
    }
}

machine reverse_range(buf: @mutable [u64], left: u64, right: u64)
    requires left <= right
    requires right <= buf.length
    requires buf.length <= 1048576u64
    terminates by right - left
{
    transition left + 1u64 >= right {
        true -> {},
        false -> {
            let hi: u64 = right - 1u64;
            let tmp: u64 = buf[left];
            buf[left] = buf[hi];
            buf[hi] = tmp;
            reverse_range(buf, left + 1u64, hi)
        }
    }
}

machine empty_state() -> State
    ensures result.count == 0u64 && !result.flag
{
    State { flag: false, count: 0u64 }
}

machine active_state() -> State
    ensures result.flag && result.count == 3u64
{
    State { flag: true, count: 3u64 }
}

machine find_val(s: @[u64], key: u64, idx: u64) -> Found
    requires idx <= s.length
    ensures !result.found || result.idx < s.length
{
    match idx < s.length {
        false -> Found { found: false, idx: 0u64 },
        true -> match s[idx] == key {
            false -> Found { found: false, idx: 0u64 },
            true -> {
                let dup: bool = match idx + 1u64 < s.length {
                    true -> s[idx + 1u64] == key,
                    false -> false
                };
                match dup {
                    true -> Found { found: false, idx: 0u64 },
                    false -> Found { found: true, idx: idx }
                }
            }
        }
    }
}

machine direct_probe(s: @[u64], idx: u64) -> Found
    ensures !result.found || result.idx < s.length
{
    Found { found: idx < s.length, idx: idx }
}

machine main() -> u8 {
    let m: u64 = mul_bounded(3u64, 7u64);
    let d: u64 = double_step(1u64, 1u64, 4u64);
    let sc: u64 = large_scale_step(10u64, 1u64, 3u64);
    mutable arr: [u64; 4] = [10u64, 20u64, 30u64, 40u64];
    reverse_range(@mutable arr[..], 0u64, 4u64);
    let st0: State = empty_state();
    let st1: State = active_state();
    let f1: Found = find_val(@arr[..], 30u64, 1u64);
    let f2: Found = direct_probe(@arr[..], 2u64);
    transition (m == 21u64) && (d == 7u64) && (sc == 11u64) &&
        (arr[0u64] == 40u64) && (arr[3u64] == 10u64) &&
        (!st0.flag) && (st0.count == 0u64) &&
        st1.flag && (st1.count == 3u64) &&
        f1.found && (f1.idx == 1u64) &&
        f2.found && (f2.idx == 2u64) {
        true -> 42u8,
        false -> 1u8
    }
}
"""

    def neg_case(name, src, status, needle):
        pkt = application_packet(src.decode())
        return (name, pkt, (status, 7 + src.index(needle)))

    neg_cases = [
        neg_case(
            "wide-mul-overflow-refused",
            rb"machine bad(a: u64, b: u64) -> u64 requires a <= 256u64 && b <= 72057594037927936u64 { a * b }" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"* b",
        ),
        neg_case(
            "transitive-ceiling-missing-bound-refused",
            rb"machine bad(s: @[u64], a: u64, b: u64) -> u64 requires a <= b && b <= s.length { a + 1u64 }" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"+ 1u64",
        ),
        neg_case(
            "scaled-order-exceeds-scale-refused",
            rb"machine need(x: u64, p: u64) -> u64 requires x <= p + p { x }" + b"\n"
            + rb"machine bad(x: u64, p: u64) -> u64 requires p < 100u64 && x <= p + p { need(x + 3u64, p + 1u64) }" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"need(x + 3u64, p + 1u64)",
        ),
        neg_case(
            "sub-one-right-off-by-one-refused",
            rb"machine need(a: u64, b: u64) -> u64 requires a <= b { a }" + b"\n"
            + rb"machine bad(lo: u64, hi: u64) -> u64 requires lo < hi && hi < 100u64 { need(lo + 1u64, hi - 1u64) }" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"need(lo + 1u64, hi - 1u64)",
        ),
        neg_case(
            "converging-rank-decreasing-lo-refused",
            rb"machine bad(lo: u64, hi: u64) -> u64 requires lo <= hi terminates by hi - lo {" + b"\n"
            + rb"    match lo > 0u64 && lo < hi { true -> bad(lo - 1u64, hi - 1u64), false -> lo }" + b"\n"
            + rb"}" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"bad(lo - 1u64, hi - 1u64)",
        ),
        neg_case(
            "result-bool-exit-wrong-flag-refused",
            rb"data State [copy] { flag: bool; }" + b"\n"
            + rb"machine bad() -> State ensures !result.flag { State { flag: true } }" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"ensures !result.flag",
        ),
        neg_case(
            "result-exact-const-wrong-val-refused",
            rb"data State [copy] { count: u64; }" + b"\n"
            + rb"machine bad() -> State ensures result.count == 0u64 { State { count: 1u64 } }" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"ensures result.count == 0u64",
        ),
        neg_case(
            "result-flag-disj-true-oob-refused",
            rb"data Found [copy] { found: bool; idx: u64; }" + b"\n"
            + rb"machine bad(s: @[u64]) -> Found ensures !result.found || result.idx < s.length { Found { found: true, idx: s.length } }" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"ensures !result.found || result.idx < s.length",
        ),
    ]

    return (
        [("wide-mul-transitive-ceilings-scaled-order-converging-rank-and-bool-exits", application_packet(pos_src.decode()), 42)],
        neg_cases,
    )


def joined_bound_subrange_ceil_offset_step_weighted_diff_and_field_bounds_cases():
    from compiler_cases import application_packet

    pos_src = rb"""
data Pair [copy] {
    count: u64;
}

machine need_le(a: u64, b: u64) -> u64
    requires a <= b
{
    a
}

machine need_lt(a: u64, b: u64) -> u64
    requires a < b
{
    a
}

machine check_joined_expr(flag: bool, r: u64) -> u64
    requires r <= 100u64
{
    let x: u64 = match flag {
        true -> {
            let k: u64 = r;
            k
        },
        false -> {
            let k: u64 = r + 1u64;
            k
        }
    };
    need_le(x, r + 1u64)
}

machine check_values_ne(s: u64, n: u64) -> u64
    requires s < n
    requires n <= 100u64
{
    match s + 1u64 != n {
        true -> need_lt(s + 1u64, n),
        false -> 0u64
    }
}

machine need_slice_bounds(s: @[u64]) -> u64
    requires s.length >= 1u64
    requires s.length <= 1024u64
{
    s[0u64]
}

machine need_slice_ceil(s: @[u64]) -> u64
    requires s.length <= 1024u64
{
    s.length
}

machine check_subrange(out: @mutable [u64], n: u64) -> u64
    requires out.length >= 1u64
    requires out.length <= 1024u64
    requires n <= out.length
{
    let a: u64 = need_slice_bounds(@out[..]);
    let b: u64 = need_slice_ceil(@out[0u64..n]);
    match a <= 100u64 && b <= 1024u64 {
        true -> a + b,
        false -> 0u64
    }
}

machine step_offset(cursor: u64, ver: u64, limit: u64) -> u64
    requires cursor <= limit
    requires limit <= 100u64
    requires ver <= cursor + 2u64
    terminates by limit - cursor
{
    match cursor == limit {
        true -> ver,
        false -> {
            let before: u64 = ver;
            let next_v: u64 = match cursor % 2u64 == 0u64 {
                true -> before,
                false -> before + 1u64
            };
            step_offset(cursor + 1u64, next_v, limit)
        }
    }
}

machine drain_wcd(a: u64, b: u64, limit: u64) -> u64
    requires a <= 8u64
    requires limit <= 16u64
    requires b <= limit
    terminates by 17u64 * (8u64 - a) + b
{
    transition b == 0u64 {
        true -> a,
        false -> match b == 1u64 && a < 8u64 {
            true -> drain_wcd(a + 1u64, limit, limit),
            false -> drain_wcd(a, b - 1u64, limit)
        }
    }
}

machine bsearch_mid(low: u64, half: u64, n: u64) -> u64
    requires low <= n
    ensures result <= n
{
    match half < n - low {
        true -> low + half,
        false -> n
    }
}

machine make_pair_slice(s: @[u64]) -> Pair
    ensures result.count <= s.length
{
    Pair { count: s.length }
}

machine make_pair_n(n: u64) -> Pair
    ensures result.count <= n
{
    Pair { count: n }
}

machine check_local_field_upper(s: @[u64]) -> u64
    requires s.length <= 1048576u64
{
    let p: Pair = make_pair_slice(s);
    p.count + 1u64
}

machine forward_local_field(s: @[u64]) -> Pair
    ensures result.count <= s.length
{
    let p: Pair = make_pair_slice(s);
    Pair { count: p.count }
}

machine forward_scalar_to_slice(s: @[u64]) -> Pair
    ensures result.count <= s.length
{
    make_pair_n(s.length)
}

machine main() -> u8 {
    let j: u64 = check_joined_expr(false, 4u64);
    let ne: u64 = check_values_ne(2u64, 5u64);
    mutable arr: [u64; 3] = [10u64, 20u64, 30u64];
    let sr: u64 = check_subrange(@mutable arr[..], 2u64);
    let of: u64 = step_offset(0u64, 1u64, 4u64);
    let w: u64 = drain_wcd(6u64, 2u64, 2u64);
    let mid: u64 = bsearch_mid(3u64, 2u64, 10u64);
    let lf: u64 = check_local_field_upper(@arr[..]);
    let p1: Pair = forward_local_field(@arr[..]);
    let p2: Pair = forward_scalar_to_slice(@arr[..]);
    transition (j == 5u64) && (ne == 3u64) && (sr == 12u64) &&
        (of == 3u64) && (w == 8u64) && (mid == 5u64) &&
        (lf == 4u64) && (p1.count == 3u64) && (p2.count == 3u64) {
        true -> 42u8,
        false -> 1u8
    }
}
"""

    def neg_case(name, src, status, needle):
        pkt = application_packet(src.decode())
        return (name, pkt, (status, 7 + src.index(needle)))

    neg_cases = [
        neg_case(
            "joined-bound-mutable-upper-refused",
            rb"machine need_le(a: u64, b: u64) -> u64 requires a <= b { a }" + b"\n"
            + rb"machine bad(flag: bool, n: u64) -> u64 requires n <= 100u64 {" + b"\n"
            + rb"    mutable r: u64 = n;" + b"\n"
            + rb"    let x: u64 = match flag { true -> { let k: u64 = n + 1u64; r = 0u64; k }, false -> { r } };" + b"\n"
            + rb"    match r <= 100u64 { true -> need_le(x, r + 1u64), false -> 0u64 }" + b"\n"
            + rb"}" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"need_le(x, r + 1u64)",
        ),
        neg_case(
            "values-ne-missing-guard-refused",
            rb"machine need_lt(a: u64, b: u64) -> u64 requires a < b { a }" + b"\n"
            + rb"machine bad(s: u64, n: u64) -> u64 requires s < n && n <= 100u64 { need_lt(s + 1u64, n) }" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"need_lt(s + 1u64, n)",
        ),
        neg_case(
            "subrange-missing-ceiling-refused",
            rb"machine need_ceil(s: @[u64]) -> u64 requires s.length <= 1024u64 { s.length }" + b"\n"
            + rb"machine bad(out: @mutable [u64]) -> u64 { need_ceil(@out[..]) }" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"need_ceil(@out[..])",
        ),
        neg_case(
            "subrange-partial-floor-refused",
            rb"machine need_nonempty(s: @[u64]) -> u64 requires s.length >= 1u64 { s[0u64] }" + b"\n"
            + rb"machine bad(out: @mutable [u64], n: u64) -> u64 requires out.length >= 1u64 && n <= out.length { need_nonempty(@out[0u64..n]) }" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"need_nonempty(@out[0u64..n])",
        ),
        neg_case(
            "offset-order-plus-two-step-refused",
            rb"machine need_off(v: u64, c: u64) -> u64 requires v <= c + 2u64 { v }" + b"\n"
            + rb"machine bad(v: u64, c: u64) -> u64 requires c < 100u64 && v <= c + 2u64 { need_off(v + 2u64, c + 1u64) }" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"need_off(v + 2u64, c + 1u64)",
        ),
        neg_case(
            "wcd-unbounded-b-refused",
            rb"machine bad(a: u64, b: u64) -> u64 requires a <= 8u64 && b <= 20u64 terminates by 17u64 * (8u64 - a) + b { a }" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            1,
            b"machine bad",
        ),
        neg_case(
            "wcd-nonincreasing-a-refused",
            rb"machine bad(a: u64, b: u64) -> u64 requires a <= 8u64 && b <= 16u64 terminates by 17u64 * (8u64 - a) + b {" + b"\n"
            + rb"    match b == 0u64 { true -> a, false -> bad(a, b) }" + b"\n"
            + rb"}" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"bad(a, b)",
        ),
        neg_case(
            "sum-below-cell-wrong-limit-refused",
            rb"machine bad(low: u64, half: u64, m: u64, n: u64) -> u64 requires low <= m ensures result <= n { match half < m - low { true -> low + half, false -> n } }" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"ensures result <= n",
        ),
        neg_case(
            "local-field-unbounded-slice-add-refused",
            rb"data Pair [copy] { count: u64; }" + b"\n"
            + rb"machine mk(s: @[u64]) -> Pair ensures result.count <= s.length { Pair { count: s.length } }" + b"\n"
            + rb"machine bad(s: @[u64]) -> u64 { let p: Pair = mk(s); p.count + 1u64 }" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"+ 1u64",
        ),
        neg_case(
            "local-field-exit-wrong-slice-refused",
            rb"data Pair [copy] { count: u64; }" + b"\n"
            + rb"machine mk(s: @[u64]) -> Pair ensures result.count <= s.length { Pair { count: s.length } }" + b"\n"
            + rb"machine bad(a: @[u64], b: @[u64]) -> Pair ensures result.count <= b.length { let p: Pair = mk(a); Pair { count: p.count } }" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"ensures result.count <= b.length",
        ),
    ]

    return (
        [("joined-bound-subrange-ceil-offset-step-weighted-diff-and-field-bounds", application_packet(pos_src.decode()), 42)],
        neg_cases,
    )


def modulo_stable_zero_sum_field_eq_widened_order_and_varsum_mid_cases():
    from compiler_cases import application_packet

    pos_src = rb"""
data Pair [copy] {
    count: u64;
}

machine need_lt_scalar(idx: u64, lim: u64) -> u64
    requires idx < lim
{
    idx
}

machine need_lt_slice(s: @[u64], idx: u64) -> u64
    requires idx < s.length
{
    s[idx]
}

machine need_le_slice(s: @[u64], count: u64) -> u64
    requires count <= s.length
{
    count
}

machine check_modulo_stable(buckets: @[u64], slot_index: u64, h: u64) -> u64
    requires buckets.length > 0u64
    requires slot_index < buckets.length
{
    let next_slot: u64 = (slot_index + 1u64) % buckets.length;
    let a: u64 = need_lt_slice(buckets, next_slot);
    let start_slot: u64 = h % buckets.length;
    let b: u64 = need_lt_scalar(start_slot, buckets.length);
    match a <= 100u64 && b <= 100u64 {
        true -> a + b,
        false -> 0u64
    }
}

machine bsearch_zero_step(n: u64, low: u64, span: u64) -> u64
    requires low <= n
    requires span <= n - low
{
    span
}

machine check_zero_sum(n: u64) -> u64 {
    bsearch_zero_step(n, 0u64, n)
}

machine keep_count(x: u64) -> Pair
    ensures result.count == x
{
    match x == 0u64 {
        true -> Pair { count: 0u64 },
        false -> Pair { count: x }
    }
}

machine forward_eq_to_slice(s: @[u64]) -> Pair
    ensures result.count <= s.length
{
    keep_count(s.length)
}

machine dedup_like(raw_count: u64) -> Pair
    ensures result.count <= raw_count
{
    match raw_count == 0u64 {
        true -> Pair { count: 0u64 },
        false -> {
            let unique: u64 = match raw_count == 1u64 {
                true -> 1u64,
                false -> raw_count
            };
            Pair { count: unique }
        }
    }
}

machine check_local_struct_slice(out: @[u64], flag: bool) -> u64 {
    let init_res: Pair = match flag {
        true -> match out.length > 0u64 {
            true -> Pair { count: 1u64 },
            false -> Pair { count: 0u64 }
        },
        false -> Pair { count: 0u64 }
    };
    need_le_slice(out, init_res.count)
}

machine widened_scan(rows: @[u64], cursor: u64, exact_count: u32) -> u32
    requires rows.length <= 1024u64
    requires cursor <= rows.length
    requires (exact_count as u64) <= cursor
    terminates by rows.length - cursor
{
    transition cursor == rows.length {
        true -> exact_count,
        false -> match rows[cursor] > 15u64 {
            true -> widened_scan(rows, cursor + 1u64, exact_count + 1u32),
            false -> widened_scan(rows, cursor + 1u64, exact_count)
        }
    }
}

machine varsum_bsearch(rows: @[u64], lo: u64, hi: u64, span: u64, target: u64) -> u64
    requires lo <= hi, hi <= rows.length, lo + span == hi
    terminates by span
{
    transition lo < hi {
        false -> lo,
        true -> {
            let half: u64 = span / 2u64;
            transition half < span {
                false -> lo,
                true -> {
                    let mid: u64 = lo + half;
                    let next_lo: u64 = mid + 1u64;
                    let cur: u64 = rows[mid];
                    transition cur < target {
                        true -> next_lo,
                        false -> varsum_bsearch(rows, lo, mid, half, target)
                    }
                }
            }
        }
    }
}

machine main() -> u8 {
    let arr: [u64; 4] = [10u64, 20u64, 30u64, 40u64];
    let m: u64 = check_modulo_stable(@arr[..], 1u64, 7u64);
    let z: u64 = check_zero_sum(5u64);
    let p1: Pair = forward_eq_to_slice(@arr[..]);
    let p2: Pair = dedup_like(1u64);
    let ls: u64 = check_local_struct_slice(@arr[..], true);
    let wc: u32 = widened_scan(@arr[..], 0u64, 0u32);
    let bs: u64 = varsum_bsearch(@arr[..], 0u64, 4u64, 4u64, 20u64);
    transition (m == 33u64) && (z == 5u64) && (p1.count == 4u64) &&
        (p2.count == 1u64) && (ls == 1u64) && (wc == 3u32) && (bs == 1u64) {
        true -> 42u8,
        false -> 1u8
    }
}
"""

    def neg_case(name, src, status, needle):
        pkt = application_packet(src.decode())
        return (name, pkt, (status, 7 + src.index(needle)))

    neg_cases = [
        neg_case(
            "modulo-mutable-divisor-refused",
            rb"machine need_lt(a: u64, b: u64) -> u64 requires a < b { a }" + b"\n"
            + rb"machine bad(n: u64, h: u64) -> u64 requires n > 0u64 {" + b"\n"
            + rb"    mutable m: u64 = n;" + b"\n"
            + rb"    match m > 0u64 { true -> { let s: u64 = h % m; m = 0u64; need_lt(s, m) }, false -> 0u64 }" + b"\n"
            + rb"}" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"need_lt(s, m)",
        ),
        neg_case(
            "zero-sum-exceeds-limit-refused",
            rb"machine step(n: u64, low: u64, span: u64) -> u64 requires low <= n && span <= n - low { span }" + b"\n"
            + rb"machine bad(m: u64, n: u64) -> u64 { step(n, 0u64, m) }" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"step(n, 0u64, m)",
        ),
        neg_case(
            "result-field-eq-param-wrong-zero-refused",
            rb"data Pair [copy] { count: u64; }" + b"\n"
            + rb"machine bad(x: u64) -> Pair ensures result.count == x { Pair { count: 0u64 } }" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"ensures result.count == x",
        ),
        neg_case(
            "result-field-eq-param-plus-one-refused",
            rb"data Pair [copy] { count: u64; }" + b"\n"
            + rb"machine bad(x: u64) -> Pair requires x < 100u64 ensures result.count == x { Pair { count: x + 1u64 } }" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"ensures result.count == x",
        ),
        neg_case(
            "result-lit-one-without-guard-refused",
            rb"data Pair [copy] { count: u64; }" + b"\n"
            + rb"machine bad(n: u64) -> Pair ensures result.count <= n { Pair { count: 1u64 } }" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"ensures result.count <= n",
        ),
        neg_case(
            "local-struct-slice-unbounded-refused",
            rb"data Pair [copy] { count: u64; }" + b"\n"
            + rb"machine need_le(s: @[u64], c: u64) -> u64 requires c <= s.length { c }" + b"\n"
            + rb"machine bad(s: @[u64]) -> u64 { let p: Pair = Pair { count: 1u64 }; need_le(s, p.count) }" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"need_le(s, p.count)",
        ),
        neg_case(
            "widened-scalar-narrowing-refused",
            rb"machine bad(a: u64, b: u32) -> u32 requires (a as u32) <= b { b }" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"requires (a as u32) <= b",
        ),
        neg_case(
            "varsum-mid-unguarded-strict-refused",
            rb"machine bad(rows: @[u64], lo: u64, hi: u64, span: u64) -> u64 requires lo <= hi, hi <= rows.length, lo + span == hi {" + b"\n"
            + rb"    let half: u64 = span / 2u64;" + b"\n"
            + rb"    let mid: u64 = lo + half;" + b"\n"
            + rb"    rows[mid]" + b"\n"
            + rb"}" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"rows[mid]",
        ),
        neg_case(
            "varsum-wrong-sum-defined-refused",
            rb"machine step(lo: u64, hi: u64, span: u64) -> u64 requires lo <= hi, lo + span == hi { span }" + b"\n"
            + rb"machine bad(lo: u64, hi: u64, span: u64) -> u64 requires lo <= hi, lo + span == hi {" + b"\n"
            + rb"    let half: u64 = span / 2u64;" + b"\n"
            + rb"    let mid: u64 = lo + half;" + b"\n"
            + rb"    step(lo, mid, span)" + b"\n"
            + rb"}" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"step(lo, mid, span)",
        ),
    ]

    return (
        [("modulo-stable-zero-sum-field-eq-widened-order-and-varsum-mid", application_packet(pos_src.decode()), 42)],
        neg_cases,
    )


def varsum_eq_field_sum_trans_scalar_plus_const_subrange_eq_and_slice_diff_cases():
    from compiler_cases import application_packet

    pos_src = rb"""
data Span [copy] {
    off: u64;
    count: u64;
}

machine bsearch_eq_diff(rows: @[u64], lo: u64, hi: u64, span: u64, target: u64) -> u64
    requires lo <= hi, hi <= rows.length, span == hi - lo
    terminates by span
{
    transition lo < hi {
        false -> lo,
        true -> {
            let half: u64 = span / 2u64;
            transition half < span {
                false -> lo,
                true -> {
                    let mid: u64 = lo + half;
                    let next_lo: u64 = mid + 1u64;
                    let right_span: u64 = hi - next_lo;
                    let cur: u64 = rows[mid];
                    transition cur < target {
                        true -> next_lo,
                        false -> bsearch_eq_diff(rows, lo, mid, half, target)
                    }
                }
            }
        }
    }
}

machine field_sum_trans(s: @[u64], sp: Span, idx: u64) -> u64 {
    match sp.off <= s.length && sp.count <= s.length - sp.off {
        false -> 0u64,
        true -> match idx < sp.count {
            false -> 0u64,
            true -> s[sp.off + idx]
        }
    }
}

machine inc_entry_count(entries: @[u64], entry_count: u64) -> u64
    requires entry_count < entries.length
    ensures result == entry_count + 1u64
{
    entry_count + 1u64
}

machine add_two_left(x: u64) -> u64
    requires x <= 100u64
    ensures result == 2u64 + x
{
    2u64 + x
}

machine check_subrange_callee(params: @[u64], authored: @[u64], out: @[u64]) -> u64
    requires params.length == authored.length
    requires params.length <= out.length
    requires params.length <= 4294967295u64
{
    match params.length > 0u64 {
        true -> params[0u64],
        false -> 0u64
    }
}

machine call_subrange_eq(all_params: @[u64], authored: @[u64], out: @[u64], start: u64, count: u64) -> u64
    requires start <= 100u64 && count <= 100u64
{
    let end: u64 = start + count;
    match authored.length == count && end <= all_params.length && count <= 4294967295u64 {
        false -> 0u64,
        true -> match count <= out.length {
            false -> 0u64,
            true -> check_subrange_callee(@all_params[start..end], authored, out)
        }
    }
}

machine sum_suffix_loop(copied: @[u64], original: @[u64], prefix_len: u64, cursor: u64, acc: u64) -> u64
    requires original.length <= 4096u64
    requires prefix_len <= original.length
    requires copied.length == original.length - prefix_len
    requires cursor <= copied.length
    requires acc <= 1000u64
    terminates by copied.length - cursor
{
    transition cursor == copied.length {
        true -> acc,
        false -> {
            let v: u64 = original[prefix_len + cursor];
            let next_acc: u64 = match v <= 100u64 && acc <= 900u64 {
                true -> acc + v,
                false -> acc
            };
            sum_suffix_loop(copied, original, prefix_len, cursor + 1u64, next_acc)
        }
    }
}

machine call_suffix_loop(enclosing: @[u64], copied: @[u64], original: @[u64]) -> u64
    requires original.length <= 4096u64
{
    transition enclosing.length <= original.length {
        false -> 0u64,
        true -> {
            transition copied.length == original.length - enclosing.length {
                false -> 0u64,
                true -> sum_suffix_loop(copied, original, enclosing.length, 0u64, 0u64)
            }
        }
    }
}

machine main() -> u8 {
    let arr: [u64; 4] = [10u64, 20u64, 30u64, 40u64];
    let enc: [u64; 2] = [10u64, 20u64];
    let cop: [u64; 2] = [30u64, 40u64];
    let bs: u64 = bsearch_eq_diff(@arr[..], 0u64, 4u64, 4u64, 20u64);
    let sp: Span = Span { off: 1u64, count: 2u64 };
    let fs: u64 = field_sum_trans(@arr[..], sp, 1u64);
    let ic: u64 = inc_entry_count(@arr[..], 3u64);
    let a2: u64 = add_two_left(5u64);
    let sr: u64 = call_subrange_eq(@arr[..], @cop[..], @arr[..], 1u64, 2u64);
    let sd: u64 = call_suffix_loop(@enc[..], @cop[..], @arr[..]);
    transition (bs == 1u64) && (fs == 30u64) && (ic == 4u64) &&
        (a2 == 7u64) && (sr == 20u64) && (sd == 70u64) {
        true -> 42u8,
        false -> 1u8
    }
}
"""

    def neg_case(name, src, status, needle):
        pkt = application_packet(src.decode())
        return (name, pkt, (status, 7 + src.index(needle)))

    neg_cases = [
        neg_case(
            "eq-diff-unguarded-strict-mid-refused",
            rb"machine bad(rows: @[u64], lo: u64, hi: u64, span: u64) -> u64" + b"\n"
            + rb"    requires lo <= hi, hi <= rows.length, span == hi - lo" + b"\n"
            + rb"{" + b"\n"
            + rb"    let half: u64 = span / 2u64;" + b"\n"
            + rb"    rows[lo + half]" + b"\n"
            + rb"}" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"rows[lo + half]",
        ),
        neg_case(
            "eq-diff-wrong-zero-call-refused",
            rb"machine step(lo: u64, hi: u64, span: u64) -> u64 requires lo <= hi, span == hi - lo { span }" + b"\n"
            + rb"machine bad(count: u64) -> u64 requires count >= 1u64 { step(1u64, count, count) }" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"step(1u64, count, count)",
        ),
        neg_case(
            "eq-diff-inv-add-wrong-sub-refused",
            rb"machine step(lo: u64, hi: u64, span: u64) -> u64 requires lo <= hi, span == hi - lo { span }" + b"\n"
            + rb"machine bad(lo: u64, other: u64, half: u64) -> u64 requires lo <= 10u64 && half <= 10u64 && other <= lo {" + b"\n"
            + rb"    let mid: u64 = lo + half;" + b"\n"
            + rb"    step(other, mid, half)" + b"\n"
            + rb"}" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"step(other, mid, half)",
        ),
        neg_case(
            "field-sum-trans-weak-inner-refused",
            rb"data Span [copy] { off: u64; count: u64; }" + b"\n"
            + rb"machine bad(s: @[u64], sp: Span, idx: u64) -> u64 {" + b"\n"
            + rb"    match sp.off <= s.length && sp.count <= s.length - sp.off {" + b"\n"
            + rb"        false -> 0u64," + b"\n"
            + rb"        true -> match idx <= sp.count { false -> 0u64, true -> s[sp.off + idx] }" + b"\n"
            + rb"    }" + b"\n"
            + rb"}" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"s[sp.off + idx]",
        ),
        neg_case(
            "field-sum-trans-mutable-span-refused",
            rb"data Span [copy] { off: u64; count: u64; }" + b"\n"
            + rb"machine bad(s: @[u64], init: Span, idx: u64) -> u64 {" + b"\n"
            + rb"    mutable sp: Span = init;" + b"\n"
            + rb"    match sp.off <= s.length && sp.count <= s.length - sp.off {" + b"\n"
            + rb"        false -> 0u64," + b"\n"
            + rb"        true -> match idx < sp.count { false -> 0u64, true -> { sp.off = s.length; s[sp.off + idx] } }" + b"\n"
            + rb"    }" + b"\n"
            + rb"}" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"+ idx",
        ),
        neg_case(
            "result-param-plus-const-wrong-const-refused",
            rb"machine bad(x: u64) -> u64 requires x <= 100u64 ensures result == x + 1u64 { x + 2u64 }" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"ensures result == x + 1u64",
        ),
        neg_case(
            "result-param-plus-const-wrong-param-refused",
            rb"machine bad(x: u64, y: u64) -> u64 requires y <= 100u64 ensures result == x + 1u64 { y + 1u64 }" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"ensures result == x + 1u64",
        ),
        neg_case(
            "subrange-len-eq-wrong-start-refused",
            rb"machine need_eq(p: @[u64], q: @[u64]) -> u64 requires p.length == q.length { p.length }" + b"\n"
            + rb"machine bad(s: @[u64], q: @[u64], a: u64, b: u64, c: u64) -> u64 requires a <= 10u64 && c <= 10u64 {" + b"\n"
            + rb"    let end: u64 = a + c;" + b"\n"
            + rb"    match q.length == c && b <= end && end <= s.length { true -> need_eq(@s[b..end], q), false -> 0u64 }" + b"\n"
            + rb"}" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"need_eq(@s[b..end], q)",
        ),
        neg_case(
            "slice-diff-eq-only-le-guard-refused",
            rb"machine need_diff(c: @[u64], o: @[u64], p: u64) -> u64 requires p <= o.length, c.length == o.length - p { c.length }" + b"\n"
            + rb"machine bad(e: @[u64], c: @[u64], o: @[u64]) -> u64 {" + b"\n"
            + rb"    match e.length <= o.length && c.length <= o.length - e.length { true -> need_diff(c, o, e.length), false -> 0u64 }" + b"\n"
            + rb"}" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"need_diff(c, o, e.length)",
        ),
        neg_case(
            "slice-diff-eq-oob-index-refused",
            rb"machine bad(c: @[u64], o: @[u64], p: u64) -> u64 requires p <= o.length, c.length == o.length - p {" + b"\n"
            + rb"    o[p + c.length]" + b"\n"
            + rb"}" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"o[p + c.length]",
        ),
    ]

    return (
        [
            ("varsum-eq-field-sum-trans-scalar-plus-const-subrange-eq-and-slice-diff",
             application_packet(pos_src.decode()), 42),
        ],
        neg_cases,
    )


def guarded_local_rank_field_result_upper_trans_word_ceil_slice_len_eq_and_sub_sum_cases():
    from compiler_cases import application_packet

    pos_src = rb"""
data Slot [copy] {
    occupied: bool;
    row_index: u64;
}

machine eq_u64(a: u64, b: u64) -> bool {
    a == b
}

machine full_bsearch_eq_diff(rows: @[u64], lo: u64, hi: u64, span: u64, target: u64) -> u64
    requires lo <= hi, hi <= rows.length, span == hi - lo
    terminates by span
{
    transition lo < hi {
        false -> lo,
        true -> {
            let half: u64 = span / 2u64;
            transition half < span {
                false -> lo,
                true -> {
                    let mid: u64 = lo + half;
                    let next_lo: u64 = mid + 1u64;
                    let right_span: u64 = hi - next_lo;
                    let cur: u64 = rows[mid];
                    transition cur < target {
                        true -> {
                            transition right_span < span {
                                true -> full_bsearch_eq_diff(rows, next_lo, hi, right_span, target),
                                false -> lo
                            }
                        },
                        false -> full_bsearch_eq_diff(rows, lo, mid, half, target)
                    }
                }
            }
        }
    }
}

machine find_field_result_upper(rows: @[u64], row_count: u64, slots: @[Slot], target: u64) -> u64
    requires row_count <= rows.length && slots.length > 0u64
    ensures result <= row_count
{
    let current: Slot = slots[0u64];
    match current.occupied {
        false -> row_count,
        true -> match current.row_index < row_count && eq_u64(rows[current.row_index], target) {
            true -> current.row_index,
            false -> row_count
        }
    }
}

machine need_bounded_slice(s: @[u64]) -> u64
    requires s.length <= 4096u64
{
    s.length
}

machine trans_slice_word_ceil(a: @[u64], b: @[u64]) -> u64
    requires a.length <= 4096u64
    requires b.length == a.length
{
    need_bounded_slice(b)
}

machine need_len_eq(param_count: u64, args: @[u64]) -> u64
    requires args.length == param_count
{
    param_count
}

machine other_slice_len_eq(params: @[u64], args: @[u64]) -> u64 {
    transition args.length != params.length {
        true -> 0u64,
        _ -> need_len_eq(params.length, args)
    }
}

machine sub_sum_rev(s: @[u64], start: u64, rem: u64) -> u64
    requires s.length <= 1048576u64
    requires start <= s.length
    requires rem <= s.length - start
{
    transition rem > 0u64 {
        true -> {
            let idx: u64 = start + (rem - 1u64);
            transition idx < s.length {
                true -> s[idx],
                false -> 0u64
            }
        },
        false -> 0u64
    }
}

machine main() -> u8 {
    let arr: [u64; 4] = [10u64, 20u64, 30u64, 40u64];
    let other: [u64; 4] = [1u64, 2u64, 3u64, 4u64];
    let slots: [Slot; 1] = [Slot { occupied: true, row_index: 2u64 }];
    let bs: u64 = full_bsearch_eq_diff(@arr[..], 0u64, 4u64, 4u64, 30u64);
    let fu: u64 = find_field_result_upper(@arr[..], 4u64, @slots[..], 30u64);
    let tc: u64 = trans_slice_word_ceil(@arr[..], @other[..]);
    let eq: u64 = other_slice_len_eq(@arr[..], @other[..]);
    let ss: u64 = sub_sum_rev(@arr[..], 1u64, 3u64);
    transition (bs == 2u64) && (fu == 2u64) && (tc == 4u64) && (eq == 4u64) && (ss == 40u64) {
        true -> 42u8,
        false -> 1u8
    }
}
"""

    def neg_case(name, src, status, needle):
        pkt = application_packet(src.decode())
        return (name, pkt, (status, 7 + src.index(needle)))

    neg_cases = [
        neg_case(
            "guarded-local-rank-weak-le-refused",
            rb"machine bad(n: u64) -> u64 terminates by n {" + b"\n"
            + rb"    let next: u64 = n;" + b"\n"
            + rb"    transition next <= n { true -> bad(next), false -> 0u64 }" + b"\n"
            + rb"}" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"bad(next)",
        ),
        neg_case(
            "guarded-local-rank-mut-local-refused",
            rb"machine bad(n: u64) -> u64 requires n > 0u64 terminates by n {" + b"\n"
            + rb"    mutable next: u64 = n - 1u64;" + b"\n"
            + rb"    transition next < n { true -> { next = n; bad(next) }, false -> 0u64 }" + b"\n"
            + rb"}" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"bad(next)",
        ),
        neg_case(
            "field-result-upper-unguarded-refused",
            rb"data Slot [copy] { row_index: u64; }" + b"\n"
            + rb"machine bad(row_count: u64, s: Slot) -> u64 ensures result <= row_count { s.row_index }" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"ensures result <= row_count",
        ),
        neg_case(
            "field-result-upper-mut-record-refused",
            rb"data Slot [copy] { row_index: u64; }" + b"\n"
            + rb"machine bad(row_count: u64, init: Slot) -> u64 ensures result <= row_count {" + b"\n"
            + rb"    mutable s: Slot = init;" + b"\n"
            + rb"    match s.row_index < row_count { true -> { s.row_index = 99u64; s.row_index }, false -> row_count }" + b"\n"
            + rb"}" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"ensures result <= row_count",
        ),
        neg_case(
            "trans-word-ceil-wrong-dir-refused",
            rb"machine need_b(s: @[u64]) -> u64 requires s.length <= 4096u64 { s.length }" + b"\n"
            + rb"machine bad(a: @[u64], b: @[u64]) -> u64 requires a.length <= 4096u64, a.length <= b.length { need_b(b) }" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"need_b(b)",
        ),
        neg_case(
            "other-slice-len-eq-only-le-refused",
            rb"machine need_eq(n: u64, s: @[u64]) -> u64 requires s.length == n { n }" + b"\n"
            + rb"machine bad(a: @[u64], b: @[u64]) -> u64 { match a.length <= b.length { true -> need_eq(a.length, b), false -> 0u64 } }" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"need_eq(a.length, b)",
        ),
        neg_case(
            "sub-sum-add-instead-of-sub-refused",
            rb"machine bad(s: @[u64], start: u64, rem: u64) -> u64" + b"\n"
            + rb"    requires start <= s.length, rem <= s.length - start, rem < 100u64" + b"\n"
            + rb"{" + b"\n"
            + rb"    start + (rem + 1u64)" + b"\n"
            + rb"}" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"+ (rem",
        ),
        neg_case(
            "sub-sum-missing-extent-refused",
            rb"machine bad(s: @[u64], start: u64, rem: u64) -> u64 requires start <= s.length, rem > 0u64 {" + b"\n"
            + rb"    start + (rem - 1u64)" + b"\n"
            + rb"}" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"+ (rem",
        ),
    ]

    return (
        [
            ("guarded-local-rank-field-result-upper-trans-word-ceil-slice-len-eq-and-sub-sum",
             application_packet(pos_src.decode()), 42),
        ],
        neg_cases,
    )


def subject_match_mul_same_i64min_cmp_succ_neq_diff_floor_and_3hop_cases():
    from compiler_cases import application_packet

    pos_src = rb"""
machine dot_or_dotdot(c: @[u8]) -> bool {
    match c.length {
        0 -> true,
        1 -> c[0] == 46u8,
        2 -> c[0] == 46u8 && c[1] == 46u8,
        _ -> false
    }
}

machine mul_pair_sum(bytes: @[u8], index: u64) -> u8
    requires index <= 32
{
    transition {
        index == 32 -> 0u8,
        index * 2 >= bytes.length || index * 2 + 1 >= bytes.length -> 0u8,
        _ -> {
            let hi: u8 = bytes[index * 2];
            let lo: u8 = bytes[index * 2 + 1];
            match hi < 100u8 && lo < 100u8 {
                true -> hi + lo,
                false -> 0u8
            }
        }
    }
}

machine negate_above_i64_min(value: i64) -> i64 {
    match value <= -9223372036854775807i64 - 1i64 {
        true -> 0i64,
        false -> {
            let mag: i64 = -value;
            mag
        }
    }
}

machine seg_dotdot(bytes: @[u8], start: u64, end: u64) -> bool
    requires start <= end, end <= bytes.length
{
    transition start < end {
        true -> {
            let s1: u64 = start + 1u64;
            transition s1 == end {
                true -> bytes[start] == 46u8,
                _ -> {
                    let s2: u64 = s1 + 1u64;
                    transition s2 == end {
                        true -> bytes[start] == 46u8 && bytes[s1] == 46u8,
                        _ -> false
                    }
                }
            }
        },
        _ -> false
    }
}

machine seg_tail_valid(pool: @[u8], start: u64, end_pos: u64) -> bool
    requires start <= end_pos, end_pos <= pool.length
{
    let len: u64 = end_pos - start;
    transition len == 0u64 {
        true -> false,
        false -> {
            transition len == 1u64 {
                true -> pool[end_pos - 1u64] != 46u8,
                false -> {
                    transition len == 2u64 {
                        true -> !(pool[end_pos - 2u64] == 46u8 && pool[end_pos - 1u64] == 46u8),
                        false -> true
                    }
                }
            }
        }
    }
}

machine need_eq_len(x: @[u64], y: @[u64]) -> u64
    requires x.length == y.length
{
    x.length
}

machine three_hop_eq(a: @[u64], b: @[u64], c: @[u64], d: @[u64]) -> u64 {
    let ok: bool = a.length == b.length && a.length == c.length && d.length == c.length;
    transition ok {
        false -> 0u64,
        true -> need_eq_len(b, d)
    }
}

machine main() -> u8 {
    let dot2: [u8; 2] = [46u8, 46u8];
    let pair: [u8; 4] = [10u8, 20u8, 3u8, 7u8];
    let w: [u64; 3] = [1u64, 2u64, 3u64];
    let d1: bool = dot_or_dotdot(@dot2[..]);
    let s1: u8 = mul_pair_sum(@pair[..], 1u64);
    let m1: i64 = negate_above_i64_min(-17i64);
    let sd: bool = seg_dotdot(@dot2[..], 0u64, 2u64);
    let tv: bool = seg_tail_valid(@pair[..], 0u64, 2u64);
    let eq: u64 = three_hop_eq(@w[..], @w[..], @w[..], @w[..]);
    transition d1 && (s1 == 10u8) && (m1 == 17i64) && sd && tv && (eq == 3u64) {
        true -> 42u8,
        false -> 1u8
    }
}
"""

    def neg_case(name, src, code, marker):
        pkt = application_packet(src.decode())
        arena_len = int.from_bytes(pkt[32:36], "little")
        arena = pkt[len(pkt) - arena_len:]
        off = arena.index(marker)
        return (name, pkt, (code, off))

    neg_cases = [
        neg_case(
            "subject-match-oob-arm-refused",
            rb"machine bad(c: @[u8]) -> bool {" + b"\n"
            + rb"    match c.length { 1 -> c[1] == 46u8, _ -> false }" + b"\n"
            + rb"}" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"c[1] == 46u8",
        ),
        neg_case(
            "mul-same-wrong-factor-refused",
            rb"machine bad(bytes: @[u8], index: u64) -> u8 requires index <= 32 {" + b"\n"
            + rb"    transition index * 2 >= bytes.length { true -> 0u8, false -> bytes[index * 3] }" + b"\n"
            + rb"}" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"bytes[index * 3]",
        ),
        neg_case(
            "mul-same-wrong-addend-refused",
            rb"machine bad(bytes: @[u8], index: u64) -> u8 requires index <= 32 {" + b"\n"
            + rb"    transition index * 2 + 1 >= bytes.length { true -> 0u8, false -> bytes[index * 2 + 2] }" + b"\n"
            + rb"}" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"bytes[index * 2 + 2]",
        ),
        neg_case(
            "i64min-cmp-weak-ge-min-refused",
            rb"machine bad(value: i64) -> i64 {" + b"\n"
            + rb"    match value < -9223372036854775807i64 - 1i64 { true -> 0i64, false -> -value }" + b"\n"
            + rb"}" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"-value }",
        ),
        neg_case(
            "succ-neq-missing-neq-refused",
            rb"machine bad(start: u64, end: u64) -> u64 requires start < end {" + b"\n"
            + rb"    let s1: u64 = start + 1u64;" + b"\n"
            + rb"    s1 + 1u64" + b"\n"
            + rb"}" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"+ 1u64\n}",
        ),
        neg_case(
            "succ-neq-mut-local-refused",
            rb"machine bad(bytes: @[u8], start: u64, end: u64) -> u8 requires start < end, end <= bytes.length {" + b"\n"
            + rb"    mutable s1: u64 = start + 1u64;" + b"\n"
            + rb"    transition s1 == end { true -> 0u8, _ -> bytes[s1] }" + b"\n"
            + rb"}" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"bytes[s1]",
        ),
        neg_case(
            "diff-floor-insufficient-k-refused",
            rb"machine bad(pool: @[u8], start: u64, end_pos: u64) -> u8 requires start <= end_pos, end_pos <= pool.length {" + b"\n"
            + rb"    let len: u64 = end_pos - start;" + b"\n"
            + rb"    transition len == 1u64 { true -> pool[end_pos - 2u64], _ -> 0u8 }" + b"\n"
            + rb"}" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"- 2u64]",
        ),
        neg_case(
            "diff-floor-mut-len-refused",
            rb"machine bad(pool: @[u8], start: u64, end_pos: u64) -> u8 requires start <= end_pos, end_pos <= pool.length {" + b"\n"
            + rb"    mutable len: u64 = end_pos - start;" + b"\n"
            + rb"    transition len == 1u64 { true -> pool[end_pos - 1u64], _ -> 0u8 }" + b"\n"
            + rb"}" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"- 1u64]",
        ),
        neg_case(
            "three-hop-eq-broken-chain-refused",
            rb"machine need_eq(x: @[u64], y: @[u64]) -> u64 requires x.length == y.length { x.length }" + b"\n"
            + rb"machine bad(a: @[u64], b: @[u64], c: @[u64], d: @[u64]) -> u64 {" + b"\n"
            + rb"    let ok: bool = a.length == b.length && c.length == d.length;" + b"\n"
            + rb"    transition ok { false -> 0u64, true -> need_eq(b, d) }" + b"\n"
            + rb"}" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"need_eq(b, d)",
        ),
        neg_case(
            "three-hop-eq-wrong-dir-refused",
            rb"machine need_eq(x: @[u64], y: @[u64]) -> u64 requires x.length == y.length { x.length }" + b"\n"
            + rb"machine bad(a: @[u64], b: @[u64], c: @[u64], d: @[u64]) -> u64 {" + b"\n"
            + rb"    let ok: bool = a.length <= b.length && a.length == c.length && d.length == c.length;" + b"\n"
            + rb"    transition ok { false -> 0u64, true -> need_eq(b, d) }" + b"\n"
            + rb"}" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"need_eq(b, d)",
        ),
    ]

    return (
        [
            ("subject-match-mul-same-i64min-cmp-succ-neq-diff-floor-and-3hop",
             application_packet(pos_src.decode()), 42),
        ],
        neg_cases,
    )


def quotient_order_slice_floor_offset_extent_call_neq_and_wrap_match_cases():
    from compiler_cases import application_packet

    pos_src = rb"""
machine halve_steps(n: u64, acc: u64) -> u64
    requires n <= 1000u64
    requires acc <= 1000u64
    terminates by n
{
    transition n == 0u64 {
        true -> acc,
        false -> {
            let half: u64 = n / 2u64;
            let rem: u64 = n - half;
            match rem >= 1u64 && acc < 1000u64 {
                true -> halve_steps(rem - 1u64, acc + 1u64),
                false -> acc
            }
        }
    }
}

machine read_half(bytes: @[u8], idx: u64) -> u8
    requires idx < bytes.length
{
    bytes[idx / 2u64]
}

machine fill_first_from_jobs(jobs: @[u64], stack: @mutable [u64], root: u64) -> u64
    requires jobs.length <= stack.length
{
    transition root < jobs.length {
        true -> {
            stack[0u64] = jobs[root];
            stack[0u64]
        },
        false -> 0u64
    }
}

machine read_plus2(bytes: @[u8], idx: u64, limit: u64) -> u8
    requires idx <= limit
    requires limit <= bytes.length - 2u64
{
    match idx < limit {
        false -> 0u8,
        true -> {
            let i2: u64 = idx + 2u64;
            bytes[i2]
        }
    }
}

machine find_cap(bytes: @[u8], pos: u64) -> u64
    requires pos <= bytes.length
    ensures result <= bytes.length
{
    pos
}

machine step_after_slice_call(bytes: @[u8], pos: u64) -> u64
    requires pos <= bytes.length
{
    let sep: u64 = find_cap(bytes, pos);
    match sep == bytes.length {
        true -> 0u64,
        _ -> sep + 1u64
    }
}

machine find_limit(lo: u64, hi: u64) -> u64
    requires lo <= hi
    ensures result <= hi
{
    lo
}

machine need_le(a: u64, b: u64) -> u64
    requires a <= b
{
    a
}

machine step_after_param_call(lo: u64, hi: u64) -> u64
    requires lo <= hi
{
    let found: u64 = find_limit(lo, hi);
    transition found == hi {
        true -> 0u64,
        false -> need_le(found + 1u64, hi)
    }
}

machine wrap_next_bucket(buckets: @[u32], slot: u64) -> u32
    requires slot < buckets.length
{
    let next_slot: u64 = match slot + 1u64 == buckets.length {
        true -> 0u64,
        false -> slot + 1u64
    };
    buckets[next_slot]
}

machine main() -> u8 {
    let data: [u8; 5] = [10u8, 20u8, 30u8, 40u8, 50u8];
    let jobs: [u64; 2] = [7u64, 9u64];
    mutable stack: [u64; 3] = [0u64, 0u64, 0u64];
    let buckets: [u32; 3] = [11u32, 22u32, 33u32];
    let hs: u64 = halve_steps(5u64, 0u64);
    let rh: u8 = read_half(@data[..], 4u64);
    let ff: u64 = fill_first_from_jobs(@jobs[..], @mutable stack[..], 1u64);
    let rp: u8 = read_plus2(@data[..], 2u64, 3u64);
    let sc: u64 = step_after_slice_call(@data[..], 2u64);
    let pc: u64 = step_after_param_call(2u64, 5u64);
    let wb: u32 = wrap_next_bucket(@buckets[..], 1u64);
    let wb2: u32 = wrap_next_bucket(@buckets[..], 2u64);
    transition (hs == 2u64) && (rh == 30u8) && (ff == 9u64) && (rp == 50u8) &&
        (sc == 3u64) && (pc == 3u64) && (wb == 33u32) && (wb2 == 11u32) {
        true -> 42u8,
        false -> 1u8
    }
}
"""

    def neg_case(name, src, code, marker):
        pkt = application_packet(src.decode())
        arena_len = int.from_bytes(pkt[32:36], "little")
        arena = pkt[len(pkt) - arena_len:]
        off = arena.index(marker)
        return (name, pkt, (code, off))

    neg_cases = [
        neg_case(
            "quotient-strict-without-pos-refused",
            rb"machine need_lt(a: u64, b: u64) -> u64 requires a < b { a }" + b"\n"
            + rb"machine bad(n: u64) -> u64 { let h: u64 = n / 2u64; need_lt(h, n) }" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"need_lt(h, n)",
        ),
        neg_case(
            "chained-sub-rank-zero-subtrahend-refused",
            rb"machine bad(n: u64) -> u64 terminates by n {" + b"\n"
            + rb"    transition n == 0u64 { true -> 0u64, false -> { let h: u64 = n / 2u64; let r: u64 = n - h; bad(r - 0u64) } }" + b"\n"
            + rb"}" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"bad(r - 0u64)",
        ),
        neg_case(
            "slice-floor-reversed-order-refused",
            rb"machine bad(jobs: @[u64], stack: @mutable [u64], root: u64) -> u64 requires stack.length <= jobs.length {" + b"\n"
            + rb"    transition root < jobs.length { true -> { stack[0u64] = 1u64; 1u64 }, false -> 0u64 }" + b"\n"
            + rb"}" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"stack[0u64] = 1u64",
        ),
        neg_case(
            "slice-floor-unguarded-refused",
            rb"machine bad(jobs: @[u64], stack: @mutable [u64]) -> u64 requires jobs.length <= stack.length {" + b"\n"
            + rb"    stack[0u64] = 1u64; 1u64" + b"\n"
            + rb"}" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"stack[0u64] = 1u64",
        ),
        neg_case(
            "offset-extent-overstep-add-refused",
            rb"machine bad(bytes: @[u8], idx: u64, limit: u64) -> u64 requires idx <= limit, limit <= bytes.length - 2u64 {" + b"\n"
            + rb"    match idx < limit { false -> 0u64, true -> idx + 4u64 }" + b"\n"
            + rb"}" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"+ 4u64 }",
        ),
        neg_case(
            "offset-extent-inclusive-idx-index-refused",
            rb"machine bad(bytes: @[u8], idx: u64, limit: u64) -> u8 requires idx <= limit, limit <= bytes.length - 2u64 {" + b"\n"
            + rb"    let i2: u64 = idx + 2u64;" + b"\n"
            + rb"    bytes[i2]" + b"\n"
            + rb"}" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"bytes[i2]",
        ),
        neg_case(
            "call-neq-missing-guard-refused",
            rb"machine find_cap(bytes: @[u8], pos: u64) -> u64 requires pos <= bytes.length ensures result <= bytes.length { pos }" + b"\n"
            + rb"machine bad(bytes: @[u8], pos: u64) -> u64 requires pos <= bytes.length { let sep: u64 = find_cap(bytes, pos); sep + 1u64 }" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"+ 1u64 }",
        ),
        neg_case(
            "call-neq-missing-ensures-refused",
            rb"machine find_raw(lo: u64, hi: u64) -> u64 { lo }" + b"\n"
            + rb"machine bad(lo: u64, hi: u64) -> u64 { let f: u64 = find_raw(lo, hi); transition f == hi { true -> 0u64, false -> f + 1u64 } }" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"+ 1u64 }",
        ),
        neg_case(
            "wrap-match-wrong-arm-refused",
            rb"machine bad(buckets: @[u32], slot: u64) -> u32 requires slot < buckets.length {" + b"\n"
            + rb"    let next_slot: u64 = match slot + 1u64 == buckets.length { true -> slot + 1u64, false -> 0u64 };" + b"\n"
            + rb"    buckets[next_slot]" + b"\n"
            + rb"}" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"buckets[next_slot]",
        ),
        neg_case(
            "wrap-match-overstep-plus2-refused",
            rb"machine bad(buckets: @[u32], slot: u64) -> u32 requires slot < buckets.length {" + b"\n"
            + rb"    let next_slot: u64 = match slot + 2u64 == buckets.length { true -> 0u64, false -> slot + 2u64 };" + b"\n"
            + rb"    buckets[next_slot]" + b"\n"
            + rb"}" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"+ 2u64 == buckets.length",
        ),
    ]

    return (
        [
            ("quotient-order-slice-floor-offset-extent-call-neq-and-wrap-match",
             application_packet(pos_src.decode()), 42),
        ],
        neg_cases,
    )


def const_field_upper_radix_ne_case_views_call_match_and_eq_index_cases():
    from compiler_cases import application_packet

    pos_src = rb"""
data DfsOut [copy] {
    ok: bool;
    out_len: u64;
}

data Tier [copy] {
    case Fast;
    case Medium;
    case Slow;
}

machine fail_out() -> DfsOut
    ensures result.out_len == 0u64
{
    DfsOut { ok: false, out_len: 0u64 }
}

machine run_dfs(jobs: @[u64], flag: bool) -> DfsOut
    ensures result.out_len <= jobs.length
{
    match flag {
        true -> DfsOut { ok: true, out_len: jobs.length },
        false -> fail_out()
    }
}

machine parse_u64_step(value: u64, byte: u8) -> u64 {
    match byte >= 48u8 && byte <= 57u8 {
        false -> 0u64,
        true -> {
            let digit: u64 = (byte - 48u8) as u64;
            let max_div: u64 = 1844674407370955161u64;
            let max_rem: u64 = 5u64;
            match value > max_div {
                true -> 0u64,
                false ->
                    match value == max_div && digit > max_rem {
                        true -> 0u64,
                        false -> value * 10u64 + digit
                    }
            }
        }
    }
}

machine tier_label(t: Tier) -> @[u8] {
    match t {
        Tier::Fast -> "fast",
        Tier::Medium -> "med",
        Tier::Slow -> "slow"
    }
}

machine find_le(hi: u64) -> u64
    ensures result <= hi
{
    hi
}

machine match_call_read(items: @[u64], hi: u64, pick_zero: bool) -> u64
    requires hi < items.length
{
    let idx: u64 = match pick_zero {
        true -> 0u64,
        false -> find_le(hi)
    };
    items[idx]
}

machine copy_eq(dst: @mutable [u8], src: @[u8]) -> u64
    requires dst.length == src.length
{
    src.length
}

machine append_subrange(buf: @mutable [u8], chunk: @[u8], cur_len: u64) -> u64 {
    let c_len: u64 = chunk.length;
    let buf_len: u64 = buf.length;
    match cur_len > buf_len {
        true -> 0u64,
        false -> {
            let rem: u64 = buf_len - cur_len;
            match c_len > rem {
                true -> 0u64,
                false -> {
                    let after_chunk: u64 = cur_len + c_len;
                    copy_eq(@mutable buf[cur_len..after_chunk], chunk)
                }
            }
        }
    }
}

machine make_count(s: @[u64]) -> DfsOut
    ensures result.out_len <= s.length
{
    DfsOut { ok: true, out_len: s.length }
}

machine need_both(a: @[u64], b: @[u64], n: u64) -> u64
    requires n <= a.length && n <= b.length
{
    n
}

machine check_equal_counts(a: @[u64], b: @[u64]) -> u64 {
    let r1: DfsOut = make_count(a);
    let r2: DfsOut = make_count(b);
    match r1.out_len != r2.out_len {
        true -> 0u64,
        _ -> need_both(a, b, r1.out_len)
    }
}

machine main() -> u8 {
    let jobs: [u64; 3] = [10u64, 20u64, 30u64];
    let other: [u64; 3] = [1u64, 2u64, 3u64];
    mutable buf: [u8; 8] = [0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8];
    let chunk: [u8; 3] = [1u8, 2u8, 3u8];
    let d: DfsOut = run_dfs(@jobs[..], false);
    let d2: DfsOut = run_dfs(@jobs[..], true);
    let p1: u64 = parse_u64_step(1844674407370955161u64, 53u8);
    let p2: u64 = parse_u64_step(12u64, 51u8);
    let lbl: @[u8] = tier_label(Tier::Fast);
    let mc: u64 = match_call_read(@jobs[..], 2u64, false);
    let ap: u64 = append_subrange(@mutable buf[..], @chunk[..], 2u64);
    let eq: u64 = check_equal_counts(@jobs[..], @other[..]);
    transition (d.out_len == 0u64) && (d2.out_len == 3u64) && (p1 == 18446744073709551615u64) &&
        (p2 == 123u64) && (lbl.length == 4u64) && (mc == 30u64) && (ap == 3u64) && (eq == 3u64) {
        true -> 42u8,
        false -> 1u8
    }
}
"""

    def neg_case(name, src, code, marker):
        pkt = application_packet(src.decode())
        arena_len = int.from_bytes(pkt[32:36], "little")
        arena = pkt[len(pkt) - arena_len:]
        off = arena.index(marker)
        return (name, pkt, (code, off))

    neg_cases = [
        neg_case(
            "const-field-upper-nonzero-without-slice-floor-refused",
            rb"data D [copy] { out_len: u64; }" + b"\n"
            + rb"machine two() -> D ensures result.out_len == 2u64 { D { out_len: 2u64 } }" + b"\n"
            + rb"machine bad(jobs: @[u64]) -> D ensures result.out_len <= jobs.length { two() }" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"ensures result.out_len <= jobs.length",
        ),
        neg_case(
            "const-field-upper-zero-strict-without-pos-refused",
            rb"data D [copy] { out_len: u64; }" + b"\n"
            + rb"machine zero() -> D ensures result.out_len == 0u64 { D { out_len: 0u64 } }" + b"\n"
            + rb"machine bad(jobs: @[u64]) -> D ensures result.out_len < jobs.length { zero() }" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"ensures result.out_len < jobs.length",
        ),
        neg_case(
            "radix-ne-wrong-max-rem-refused",
            rb"machine bad(value: u64, byte: u8) -> u64 {" + b"\n"
            + rb"    match byte >= 48u8 && byte <= 57u8 { false -> 0u64, true -> {" + b"\n"
            + rb"        let digit: u64 = (byte - 48u8) as u64;" + b"\n"
            + rb"        let max_div: u64 = 1844674407370955161u64; let max_rem: u64 = 6u64;" + b"\n"
            + rb"        match value > max_div { true -> 0u64, false -> match value == max_div && digit > max_rem { true -> 0u64, false -> value * 10u64 + digit } }" + b"\n"
            + rb"    } }" + b"\n"
            + rb"}" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"+ digit }",
        ),
        neg_case(
            "radix-ne-mut-max-div-refused",
            rb"machine bad(value: u64) -> u64 {" + b"\n"
            + rb"    mutable max_div: u64 = 1844674407370955161u64;" + b"\n"
            + rb"    match value > max_div { true -> 0u64, false -> value * 10u64 }" + b"\n"
            + rb"}" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"* 10u64 }",
        ),
        neg_case(
            "case-match-view-local-array-escape-refused",
            rb"data Tier [copy] { case A; case B; }" + b"\n"
            + rb"machine bad(t: Tier) -> @[u8] {" + b"\n"
            + rb"    let loc: [u8; 2] = [1u8, 2u8];" + b"\n"
            + rb"    match t { Tier::A -> \"ok\", Tier::B -> @loc[..] }" + b"\n"
            + rb"}" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            1,
            b"\n}\nmachine main()",
        ),
        neg_case(
            "view-input-two-slices-ambiguous-refused",
            rb"machine bad(a: @[u8], b: @[u8]) -> @[u8] { a }" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"machine bad(",
        ),
        neg_case(
            "match-call-param-upper-oob-refused",
            rb"machine find_le(hi: u64) -> u64 ensures result <= hi { hi }" + b"\n"
            + rb"machine bad(items: @[u64], hi: u64, f: bool) -> u64 requires hi <= items.length {" + b"\n"
            + rb"    let idx: u64 = match f { true -> 0u64, false -> find_le(hi) };" + b"\n"
            + rb"    items[idx]" + b"\n"
            + rb"}" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"items[idx]",
        ),
        neg_case(
            "match-call-param-upper-no-ensures-refused",
            rb"machine find_raw(hi: u64) -> u64 { hi }" + b"\n"
            + rb"machine bad(items: @[u64], hi: u64, f: bool) -> u64 requires hi < items.length {" + b"\n"
            + rb"    let idx: u64 = match f { true -> 0u64, false -> find_raw(hi) };" + b"\n"
            + rb"    items[idx]" + b"\n"
            + rb"}" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"items[idx]",
        ),
        neg_case(
            "slice-len-alias-mut-local-refused",
            rb"machine copy_eq(dst: @mutable [u8], src: @[u8]) -> u64 requires dst.length == src.length { src.length }" + b"\n"
            + rb"machine bad(buf: @mutable [u8], chunk: @[u8]) -> u64 requires chunk.length <= buf.length {" + b"\n"
            + rb"    mutable c_len: u64 = chunk.length;" + b"\n"
            + rb"    copy_eq(@mutable buf[0u64..c_len], chunk)" + b"\n"
            + rb"}" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"..c_len]",
        ),
        neg_case(
            "slice-len-alias-wrong-slice-refused",
            rb"machine copy_eq(dst: @mutable [u8], src: @[u8]) -> u64 requires dst.length == src.length { src.length }" + b"\n"
            + rb"machine bad(buf: @mutable [u8], chunk: @[u8], other: @[u8]) -> u64 requires other.length <= buf.length {" + b"\n"
            + rb"    let c_len: u64 = other.length;" + b"\n"
            + rb"    copy_eq(@mutable buf[0u64..c_len], chunk)" + b"\n"
            + rb"}" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"..c_len]",
        ),
        neg_case(
            "eq-index-peer-wrong-polarity-refused",
            rb"data D [copy] { out_len: u64; }" + b"\n"
            + rb"machine make_c(s: @[u64]) -> D ensures result.out_len <= s.length { D { out_len: s.length } }" + b"\n"
            + rb"machine need_both(a: @[u64], b: @[u64], n: u64) -> u64 requires n <= a.length && n <= b.length { n }" + b"\n"
            + rb"machine bad(a: @[u64], b: @[u64]) -> u64 {" + b"\n"
            + rb"    let r1: D = make_c(a); let r2: D = make_c(b);" + b"\n"
            + rb"    match r1.out_len != r2.out_len { true -> need_both(a, b, r1.out_len), _ -> 0u64 }" + b"\n"
            + rb"}" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"need_both(a, b, r1.out_len)",
        ),
        neg_case(
            "eq-index-peer-mut-local-refused",
            rb"data D [copy] { out_len: u64; }" + b"\n"
            + rb"machine make_c(s: @[u64]) -> D ensures result.out_len <= s.length { D { out_len: s.length } }" + b"\n"
            + rb"machine need_both(a: @[u64], b: @[u64], n: u64) -> u64 requires n <= a.length && n <= b.length { n }" + b"\n"
            + rb"machine bad(a: @[u64], b: @[u64]) -> u64 {" + b"\n"
            + rb"    let r1: D = make_c(a); mutable r2: D = make_c(b);" + b"\n"
            + rb"    match r1.out_len != r2.out_len { true -> 0u64, _ -> need_both(a, b, r1.out_len) }" + b"\n"
            + rb"}" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"need_both(a, b, r1.out_len)",
        ),
    ]

    return (
        [
            ("const-field-upper-radix-ne-case-views-call-match-and-eq-index",
             application_packet(pos_src.decode()), 42),
        ],
        neg_cases,
    )


def diff_floor_carrier_ne_span_sum_slice_borrows_and_mut_slice_read_cases():
    """PR #94: literal-subtrahend diff_floor_place, carrier-max ne_tighten,
    record-field slice_sum_order, shared slice element borrows with indexed-borrow
    field-bound soundness guards, and range-preserved mutable SliceRead bounds."""
    from compiler_cases import application_packet
    pos_src = (
        rb"data Span [copy] { start: u64; len: u64; }" + b"\n"
        + rb"data Digest [copy] { bytes: [u8; 4]; }" + b"\n"
        + rb"// 1. diff_floor_place with positive literal subtrahend (last_index = count - 1; last_index == 1 => entries[1])" + b"\n"
        + rb"machine pick_second(entries: @[u8], count: u64) -> u8 requires count <= entries.length {" + b"\n"
        + rb"    match count == 0u64 {" + b"\n"
        + rb"        true -> 0u8," + b"\n"
        + rb"        false -> {" + b"\n"
        + rb"            let last_idx: u64 = count - 1u64;" + b"\n"
        + rb"            match last_idx == 1u64 { true -> entries[1u64], false -> entries[0u64] }" + b"\n"
        + rb"        }" + b"\n"
        + rb"    }" + b"\n"
        + rb"}" + b"\n"
        + rb"// 2. carrier-max ne_tighten (rows != max_u64 => rows + 1u64 fits)" + b"\n"
        + rb"machine inc_checked(rows: u64) -> u64 {" + b"\n"
        + rb"    let max_u64: u64 = 18446744073709551615u64;" + b"\n"
        + rb"    transition rows == max_u64 { true -> 0u64, false -> rows + 1u64 }" + b"\n"
        + rb"}" + b"\n"
        + rb"// 3. record-field slice_sum_order (a.len <= pool.length - a.start && offset < a.len => pool[a.start + offset], @pool[a.start..a.start + a.len])" + b"\n"
        + rb"machine slice_len_helper(s: @[u8]) -> u64 { s.length }" + b"\n"
        + rb"machine span_byte(pool: @[u8], a: Span, offset: u64) -> u8" + b"\n"
        + rb"    requires a.start <= pool.length" + b"\n"
        + rb"    requires a.len <= pool.length - a.start" + b"\n"
        + rb"    requires offset <= a.len" + b"\n"
        + rb"{" + b"\n"
        + rb"    let n: u64 = slice_len_helper(@pool[a.start..a.start + a.len]);" + b"\n"
        + rb"    match offset < a.len && n == a.len { true -> pool[a.start + offset], false -> 0u8 }" + b"\n"
        + rb"}" + b"\n"
        + rb"machine run_span(pool: @[u8], sp: Span) -> u8 {" + b"\n"
        + rb"    match sp.start <= pool.length && sp.len <= pool.length - sp.start && 1u64 <= sp.len {" + b"\n"
        + rb"        true -> span_byte(pool, sp, 1u64)," + b"\n"
        + rb"        false -> 0u8" + b"\n"
        + rb"    }" + b"\n"
        + rb"}" + b"\n"
        + rb"// 4. shared slice element borrows (@packages[i], @packages[j])" + b"\n"
        + rb"machine digest_sum(a: @Digest, b: @Digest) -> u8 {" + b"\n"
        + rb"    let x: u8 = a.bytes[1u64];" + b"\n"
        + rb"    let y: u8 = b.bytes[2u64];" + b"\n"
        + rb"    match x <= 100u8 && y <= 100u8 { true -> x + y, false -> 0u8 }" + b"\n"
        + rb"}" + b"\n"
        + rb"machine check_digests(pkgs: @[Digest]) -> u8 {" + b"\n"
        + rb"    match pkgs.length >= 2u64 { true -> digest_sum(@pkgs[0u64], @pkgs[1u64]), false -> 0u8 }" + b"\n"
        + rb"}" + b"\n"
        + rb"// 5. guarded mutable SliceRead decrement" + b"\n"
        + rb"machine dec_slot(inbound: @mutable [u64], idx: u64) -> u64 requires idx < inbound.length {" + b"\n"
        + rb"    mutable out: u64 = 0u64;" + b"\n"
        + rb"    match inbound[idx] > 0u64 {" + b"\n"
        + rb"        true -> {" + b"\n"
        + rb"            let rem: u64 = inbound[idx] - 1u64;" + b"\n"
        + rb"            inbound[idx] = rem;" + b"\n"
        + rb"            out = rem;" + b"\n"
        + rb"        }," + b"\n"
        + rb"        false -> {}" + b"\n"
        + rb"    };" + b"\n"
        + rb"    out" + b"\n"
        + rb"}" + b"\n"
        + rb"machine main() -> u8 reaches none {" + b"\n"
        + rb"    let arr: [u8; 4] = [3u8, 10u8, 7u8, 5u8];" + b"\n"
        + rb"    let a: u8 = pick_second(@arr[0u64..2u64], 2u64);" + b"\n"
        + rb"    let b: u64 = inc_checked(4u64);" + b"\n"
        + rb"    let sp: Span = Span { start: 1u64, len: 2u64 };" + b"\n"
        + rb"    let c: u8 = run_span(@arr[0u64..4u64], sp);" + b"\n"
        + rb"    let ds: [Digest; 2] = [Digest { bytes: [1u8, 11u8, 2u8, 3u8] }, Digest { bytes: [4u8, 5u8, 9u8, 6u8] }];" + b"\n"
        + rb"    let d: u8 = check_digests(@ds[0u64..2u64]);" + b"\n"
        + rb"    mutable inb: [u64; 2] = [1u64, 6u64];" + b"\n"
        + rb"    let e: u64 = dec_slot(@mutable inb[0u64..2u64], 1u64);" + b"\n"
        + rb"    // a=10, b=5, c=7, d=11+9=20, e=5, inb[1]=5 -> a+c+d = 37; b==5 && e==5 && inb[1]==5 => 37+5=42" + b"\n"
        + rb"    match a == 10u8 && b == 5u64 && c == 7u8 && d == 20u8 && e == 5u64 && inb[1u64] == 5u64 {" + b"\n"
        + rb"        true -> 42u8," + b"\n"
        + rb"        false -> 1u8" + b"\n"
        + rb"    }" + b"\n"
        + rb"}"
    )

    def neg_case(name, src, code, marker):
        pkt = application_packet(src.decode())
        arena_len = int.from_bytes(pkt[32:36], "little")
        arena = pkt[len(pkt) - arena_len:]
        off = arena.index(marker)
        return (name, pkt, (code, off))

    neg_cases = [
        neg_case(
            "diff-floor-off-by-one-refused",
            rb"machine bad(entries: @[u8], count: u64) -> u8 requires count <= entries.length {" + b"\n"
            + rb"    match count == 0u64 {" + b"\n"
            + rb"        true -> 0u8," + b"\n"
            + rb"        false -> { let last: u64 = count - 1u64; match last == 1u64 { true -> entries[2u64], false -> 0u8 } }" + b"\n"
            + rb"    }" + b"\n"
            + rb"}" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"entries[2u64]",
        ),
        neg_case(
            "diff-floor-zero-sub-refused",
            rb"machine bad(entries: @[u8], count: u64) -> u8 requires count <= entries.length {" + b"\n"
            + rb"    let same: u64 = count - 0u64;" + b"\n"
            + rb"    match same == 1u64 { true -> entries[1u64], false -> 0u8 }" + b"\n"
            + rb"}" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"entries[1u64]",
        ),
        neg_case(
            "carrier-ne-max-wrong-const-refused",
            rb"machine bad(rows: u64) -> u64 {" + b"\n"
            + rb"    let almost: u64 = 18446744073709551614u64;" + b"\n"
            + rb"    transition rows == almost { true -> 0u64, false -> rows + 1u64 }" + b"\n"
            + rb"}" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"+ 1u64",
        ),
        neg_case(
            "carrier-ne-max-add-two-refused",
            rb"machine bad(rows: u64) -> u64 {" + b"\n"
            + rb"    let max_u64: u64 = 18446744073709551615u64;" + b"\n"
            + rb"    transition rows == max_u64 { true -> 0u64, false -> rows + 2u64 }" + b"\n"
            + rb"}" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"+ 2u64",
        ),
        neg_case(
            "span-field-offset-le-index-refused",
            rb"data Span [copy] { start: u64; len: u64; }" + b"\n"
            + rb"machine bad(pool: @[u8], a: Span, offset: u64) -> u8" + b"\n"
            + rb"    requires a.start <= pool.length && a.len <= pool.length - a.start && offset <= a.len" + b"\n"
            + rb"{ pool[a.start + offset] }" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"+ offset]",
        ),
        neg_case(
            "span-field-no-extent-refused",
            rb"data Span [copy] { start: u64; len: u64; }" + b"\n"
            + rb"machine bad(pool: @[u8], a: Span, offset: u64) -> u64" + b"\n"
            + rb"    requires a.start <= pool.length && offset < a.len" + b"\n"
            + rb"{ a.start + offset }" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"+ offset",
        ),
        neg_case(
            "slice-element-borrow-mut-from-shared-refused",
            rb"data D [copy] { x: u64; }" + b"\n"
            + rb"machine bump(d: @mutable D) -> u64 { d.x }" + b"\n"
            + rb"machine bad(xs: @[D]) -> u64 requires xs.length > 0u64 { bump(@mutable xs[0u64]) }" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            1,
            b"xs[0u64]",
        ),
        neg_case(
            "slice-element-borrow-oob-refused",
            rb"data D [copy] { x: u64; }" + b"\n"
            + rb"machine peek(d: @D) -> u64 { d.x }" + b"\n"
            + rb"machine bad(xs: @[D], idx: u64) -> u64 { peek(@xs[idx]) }" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"xs[idx]",
        ),
        neg_case(
            "slice-element-borrow-aliasing-mut-refused",
            rb"data D [copy] { x: u64; }" + b"\n"
            + rb"machine pair_use(a: @mutable D, b: @D) -> u64 { a.x = b.x; a.x }" + b"\n"
            + rb"machine bad(xs: @mutable [D]) -> u64 requires xs.length >= 2u64 { pair_use(@mutable xs[0u64], @xs[1u64]) }" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            1,
            b"machine bad(",
        ),
        neg_case(
            "slice-element-borrow-field-bound-refused",
            rb"data Pair [copy] { a: u64; b: u64; }" + b"\n"
            + rb"machine need_b_pos(p: @Pair) -> u64 requires p.b > 0u64 { p.b - 1u64 }" + b"\n"
            + rb"machine bad(xs: @[Pair]) -> u64 requires xs.length > 0u64 { need_b_pos(@xs[0u64]) }" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"need_b_pos(@xs[0u64])",
        ),
        neg_case(
            "mut-slice-read-guard-clobbered-refused",
            rb"machine bad(inbound: @mutable [u64], idx: u64, other: u64) -> u64 requires idx < inbound.length && other < inbound.length {" + b"\n"
            + rb"    match inbound[idx] > 0u64 {" + b"\n"
            + rb"        true -> { inbound[other] = 0u64; inbound[idx] - 1u64 }," + b"\n"
            + rb"        false -> 0u64" + b"\n"
            + rb"    }" + b"\n"
            + rb"}" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"- 1u64",
        ),
        neg_case(
            "mut-slice-read-guard-off-by-one-refused",
            rb"machine bad(inbound: @mutable [u64], idx: u64) -> u64 requires idx < inbound.length {" + b"\n"
            + rb"    match inbound[idx] >= 0u64 {" + b"\n"
            + rb"        true -> { let r: u64 = inbound[idx] - 1u64; r }," + b"\n"
            + rb"        false -> 0u64" + b"\n"
            + rb"    }" + b"\n"
            + rb"}" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"- 1u64",
        ),
    ]

    return (
        [
            ("diff-floor-carrier-ne-span-sum-slice-borrows-and-mut-slice-read",
             application_packet(pos_src.decode()), 42),
        ],
        neg_cases,
    )


def nested_case_coverage_conditional_contracts_and_match_order_cases():
    """PR #95: nested same-enum case coverage isolation, conditional entry/exit
    contracts (`!flag || x </<= limit`), conditional result-field strictness for
    indexing and `+ 1u64`, and MatchExpr left operands in scalar order proofs."""
    from compiler_cases import application_packet
    pos_src = (
        rb"data Mode [copy] { case A; case B; case C; case D; }" + b"\n"
        + rb"data Hit [copy] { found: bool; index: u64; }" + b"\n"
        + rb"// 1. Nested exhaustive transition on the same enum declaration" + b"\n"
        + rb"machine mode_covers(a: Mode, b: Mode) -> u8 {" + b"\n"
        + rb"    transition a {" + b"\n"
        + rb"        Mode::A -> 1u8," + b"\n"
        + rb"        Mode::B -> { transition b { Mode::B -> 2u8, _ -> 3u8 } }," + b"\n"
        + rb"        Mode::C -> { transition b { Mode::A -> 4u8, _ -> 5u8 } }," + b"\n"
        + rb"        Mode::D -> { transition b { Mode::D -> 6u8, _ -> 7u8 } }" + b"\n"
        + rb"    }" + b"\n"
        + rb"}" + b"\n"
        + rb"// 2 & 3. Conditional requires + conditional ensures across recursion and caller" + b"\n"
        + rb"machine find_last(bytes: @[u8], idx: u64, found: bool, last_pos: u64, target: u8) -> Hit" + b"\n"
        + rb"    requires idx <= bytes.length" + b"\n"
        + rb"    requires !found || last_pos < bytes.length" + b"\n"
        + rb"    ensures !result.found || result.index < bytes.length" + b"\n"
        + rb"    terminates by bytes.length - idx" + b"\n"
        + rb"{" + b"\n"
        + rb"    match idx < bytes.length {" + b"\n"
        + rb"        false -> Hit { found: found, index: last_pos }," + b"\n"
        + rb"        true -> match bytes[idx] == target {" + b"\n"
        + rb"            true -> find_last(bytes, idx + 1u64, true, idx, target)," + b"\n"
        + rb"            false -> find_last(bytes, idx + 1u64, found, last_pos, target)" + b"\n"
        + rb"        }" + b"\n"
        + rb"    }" + b"\n"
        + rb"}" + b"\n"
        + rb"machine slice_tail_len(bytes: @[u8], start: u64) -> u64 requires start <= bytes.length { bytes.length - start }" + b"\n"
        + rb"machine lookup_after(bytes: @[u8], target: u8) -> u8 {" + b"\n"
        + rb"    let hit: Hit = find_last(bytes, 0u64, false, 0u64, target);" + b"\n"
        + rb"    let byte_at: u8 = match !hit.found { true -> 0u8, false -> bytes[hit.index] };" + b"\n"
        + rb"    let rem: u64 = match hit.found { false -> 0u64, true -> slice_tail_len(bytes, hit.index + 1u64) };" + b"\n"
        + rb"    match byte_at == 10u8 && rem == 2u64 { true -> 10u8, false -> 0u8 }" + b"\n"
        + rb"}" + b"\n"
        + rb"// 3b. Scalar conditional requires (`!ok || x <= limit`)" + b"\n"
        + rb"machine check_scalar(ok: bool, x: u64, limit: u64) -> u64 requires !ok || x <= limit {" + b"\n"
        + rb"    match ok { true -> limit - x, false -> 0u64 }" + b"\n"
        + rb"}" + b"\n"
        + rb"machine relay_scalar(ok: bool, x: u64, limit: u64) -> u64 requires !ok || x <= limit {" + b"\n"
        + rb"    check_scalar(ok, x, limit)" + b"\n"
        + rb"}" + b"\n"
        + rb"// 4. MatchExpr left operand in prove_actual_scalar_order" + b"\n"
        + rb"machine need_le(pos: u64, count: u64) -> u64 requires pos <= count { count - pos }" + b"\n"
        + rb"machine match_order(count: u64, flag: bool) -> u64 {" + b"\n"
        + rb"    match count == 0u64 {" + b"\n"
        + rb"        true -> 0u64," + b"\n"
        + rb"        false -> {" + b"\n"
        + rb"            let last: u64 = count - 1u64;" + b"\n"
        + rb"            let pos: u64 = match flag {" + b"\n"
        + rb"                true -> 0u64," + b"\n"
        + rb"                false -> match last == 1u64 { true -> 1u64, false -> last }" + b"\n"
        + rb"            };" + b"\n"
        + rb"            need_le(pos, count)" + b"\n"
        + rb"        }" + b"\n"
        + rb"    }" + b"\n"
        + rb"}" + b"\n"
        + rb"machine main() -> u8 reaches none {" + b"\n"
        + rb"    let m1: u8 = mode_covers(Mode::B, Mode::B);" + b"\n"
        + rb"    let m2: u8 = mode_covers(Mode::D, Mode::D);" + b"\n"
        + rb"    let arr: [u8; 4] = [1u8, 10u8, 2u8, 3u8];" + b"\n"
        + rb"    let a: u8 = lookup_after(@arr[0u64..4u64], 10u8);" + b"\n"
        + rb"    let b: u64 = relay_scalar(false, 99u64, 5u64);" + b"\n"
        + rb"    let c: u64 = relay_scalar(true, 3u64, 15u64);" + b"\n"
        + rb"    let d: u64 = match_order(2u64, false);" + b"\n"
        + rb"    // m1=2, m2=6, a=10, b=0, c=12, d=1 -> m1+m2+a=18; b==0 && c==12 && d==1 => 42" + b"\n"
        + rb"    match m1 == 2u8 && m2 == 6u8 && a == 10u8 && b == 0u64 && c == 12u64 && d == 1u64 {" + b"\n"
        + rb"        true -> 42u8," + b"\n"
        + rb"        false -> 1u8" + b"\n"
        + rb"    }" + b"\n"
        + rb"}"
    )

    def neg_case(name, src, code, marker):
        pkt = application_packet(src.decode())
        arena_len = int.from_bytes(pkt[32:36], "little")
        arena = pkt[len(pkt) - arena_len:]
        off = arena.index(marker)
        return (name, pkt, (code, off))

    neg_cases = [
        neg_case(
            "nested-case-missing-outer-arm-refused",
            rb"data Mode [copy] { case A; case B; case C; case D; }" + b"\n"
            + rb"machine bad(a: Mode, b: Mode) -> u8 {" + b"\n"
            + rb"    transition a {" + b"\n"
            + rb"        Mode::A -> 1u8," + b"\n"
            + rb"        Mode::B -> { transition b { Mode::D -> 2u8, _ -> 3u8 } }," + b"\n"
            + rb"        Mode::C -> 4u8" + b"\n"
            + rb"    }" + b"\n"
            + rb"}" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            1,
            b"-> 1u8,",
        ),
        neg_case(
            "cond-ensures-recursive-wrong-slice-refused",
            rb"data Hit [copy] { found: bool; index: u64; }" + b"\n"
            + rb"machine helper(other: @[u8]) -> Hit ensures !result.found || result.index < other.length {" + b"\n"
            + rb"    Hit { found: false, index: 0u64 }" + b"\n"
            + rb"}" + b"\n"
            + rb"machine bad(bytes: @[u8], other: @[u8]) -> Hit ensures !result.found || result.index < bytes.length {" + b"\n"
            + rb"    helper(other)" + b"\n"
            + rb"}" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"ensures !result.found || result.index < bytes.length",
        ),
        neg_case(
            "cond-ensures-unguarded-index-refused",
            rb"data Hit [copy] { found: bool; index: u64; }" + b"\n"
            + rb"machine find(bytes: @[u8]) -> Hit ensures !result.found || result.index < bytes.length {" + b"\n"
            + rb"    Hit { found: false, index: 0u64 }" + b"\n"
            + rb"}" + b"\n"
            + rb"machine bad(bytes: @[u8]) -> u8 {" + b"\n"
            + rb"    let hit: Hit = find(bytes);" + b"\n"
            + rb"    bytes[hit.index]" + b"\n"
            + rb"}" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"bytes[hit.index]",
        ),
        neg_case(
            "cond-ensures-wrong-polarity-index-refused",
            rb"data Hit [copy] { found: bool; index: u64; }" + b"\n"
            + rb"machine find(bytes: @[u8]) -> Hit ensures !result.found || result.index < bytes.length {" + b"\n"
            + rb"    Hit { found: false, index: 0u64 }" + b"\n"
            + rb"}" + b"\n"
            + rb"machine bad(bytes: @[u8]) -> u8 {" + b"\n"
            + rb"    let hit: Hit = find(bytes);" + b"\n"
            + rb"    match hit.found { false -> bytes[hit.index], true -> 0u8 }" + b"\n"
            + rb"}" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"bytes[hit.index]",
        ),
        neg_case(
            "cond-ensures-wrong-polarity-add-refused",
            rb"data Hit [copy] { found: bool; index: u64; }" + b"\n"
            + rb"machine find(bytes: @[u8]) -> Hit ensures !result.found || result.index < bytes.length {" + b"\n"
            + rb"    Hit { found: false, index: 0u64 }" + b"\n"
            + rb"}" + b"\n"
            + rb"machine bad(bytes: @[u8]) -> u64 {" + b"\n"
            + rb"    let hit: Hit = find(bytes);" + b"\n"
            + rb"    match hit.found { false -> hit.index + 1u64, true -> 0u64 }" + b"\n"
            + rb"}" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"+ 1u64",
        ),
        neg_case(
            "cond-ensures-mut-local-refused",
            rb"data Hit [copy] { found: bool; index: u64; }" + b"\n"
            + rb"machine find(bytes: @[u8]) -> Hit ensures !result.found || result.index < bytes.length {" + b"\n"
            + rb"    Hit { found: false, index: 0u64 }" + b"\n"
            + rb"}" + b"\n"
            + rb"machine bad(bytes: @[u8]) -> u8 {" + b"\n"
            + rb"    mutable hit: Hit = find(bytes);" + b"\n"
            + rb"    match hit.found { true -> bytes[hit.index], false -> 0u8 }" + b"\n"
            + rb"}" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"bytes[hit.index]",
        ),
        neg_case(
            "cond-requires-true-unproved-refused",
            rb"machine callee(bytes: @[u8], found: bool, pos: u64) -> u8 requires !found || pos < bytes.length {" + b"\n"
            + rb"    match found { true -> bytes[pos], false -> 0u8 }" + b"\n"
            + rb"}" + b"\n"
            + rb"machine bad(bytes: @[u8], pos: u64) -> u8 {" + b"\n"
            + rb"    callee(bytes, true, pos)" + b"\n"
            + rb"}" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"callee(bytes, true, pos)",
        ),
        neg_case(
            "cond-requires-body-unguarded-refused",
            rb"machine bad(bytes: @[u8], found: bool, pos: u64) -> u8 requires !found || pos < bytes.length {" + b"\n"
            + rb"    bytes[pos]" + b"\n"
            + rb"}" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"bytes[pos]",
        ),
        neg_case(
            "cond-requires-body-wrong-polarity-refused",
            rb"machine bad(bytes: @[u8], found: bool, pos: u64) -> u8 requires !found || pos < bytes.length {" + b"\n"
            + rb"    match found { false -> bytes[pos], true -> 0u8 }" + b"\n"
            + rb"}" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"bytes[pos]",
        ),
        neg_case(
            "cond-requires-scalar-unproved-refused",
            rb"machine callee(ok: bool, x: u64, limit: u64) -> u64 requires !ok || x <= limit {" + b"\n"
            + rb"    match ok { true -> limit - x, false -> 0u64 }" + b"\n"
            + rb"}" + b"\n"
            + rb"machine bad(x: u64, limit: u64) -> u64 {" + b"\n"
            + rb"    callee(true, x, limit)" + b"\n"
            + rb"}" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"callee(true, x, limit)",
        ),
        neg_case(
            "match-left-arm-exceeds-limit-refused",
            rb"machine need_le(pos: u64, count: u64) -> u64 requires pos <= count { count - pos }" + b"\n"
            + rb"machine bad(count: u64, extra: u64, flag: bool) -> u64 {" + b"\n"
            + rb"    let pos: u64 = match flag { true -> 0u64, false -> extra };" + b"\n"
            + rb"    need_le(pos, count)" + b"\n"
            + rb"}" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"need_le(pos, count)",
        ),
    ]

    return (
        [
            ("nested-case-coverage-conditional-contracts-and-match-order",
             application_packet(pos_src.decode()), 42),
        ],
        neg_cases,
    )


def zero_value_modus_tollens_and_bool_entry_cases():
    """PR #96: zero_value::<T>() with strict zeroability checking, modus tollens
    on negated conjunctions and positive disjunctions (with stable shared-slice
    projections), and boolean parameter/field entry contracts (`requires p.f`)."""
    from compiler_cases import application_packet
    pos_src = (
        rb"data Row [copy] { tag: u32; active: bool; }" + b"\n"
        + rb"data Tag [copy] { case Empty; case Full(v: u64); }" + b"\n"
        + rb"data Wrap [copy] { case Zero(count: u64); case Other; }" + b"\n"
        + rb"data Step [copy] { is_case: bool; kind: u8; }" + b"\n"
        + rb"data Stream [copy] { finished: bool; token_len: u64; }" + b"\n"
        + rb"// 1. zero_value::<T>() across scalars, fixed arrays, records, and sums" + b"\n"
        + rb"machine test_zero_values() -> u8 {" + b"\n"
        + rb"    let z_u64: u64 = zero_value::<u64>();" + b"\n"
        + rb"    let z_bool: bool = zero_value::<bool>();" + b"\n"
        + rb"    let z_flags: [bool; 4] = zero_value::<[bool; 4]>();" + b"\n"
        + rb"    let z_words: [u32; 4] = zero_value::<[u32; 4]>();" + b"\n"
        + rb"    let z_rows: [Row; 2] = zero_value::<[Row; 2]>();" + b"\n"
        + rb"    let z_row: Row = zero_value::<Row>();" + b"\n"
        + rb"    let z_tag: Tag = zero_value::<Tag>();" + b"\n"
        + rb"    let z_wrap: Wrap = zero_value::<Wrap>();" + b"\n"
        + rb"    let tag_ok: bool = match z_tag { Tag::Empty -> true, _ -> false };" + b"\n"
        + rb"    let wrap_ok: bool = match z_wrap { Wrap::Zero { count } -> count == 0u64, _ -> false };" + b"\n"
        + rb"    match z_u64 == 0u64 && !z_bool && !z_flags[3u64] && z_words[2u64] == 0u32 &&" + b"\n"
        + rb"        z_rows[1u64].tag == 0u32 && !z_rows[1u64].active && !z_row.active && tag_ok && wrap_ok {" + b"\n"
        + rb"        true -> 10u8," + b"\n"
        + rb"        false -> 0u8" + b"\n"
        + rb"    }" + b"\n"
        + rb"}" + b"\n"
        + rb"// 2a. Modus tollens on negated conjunction with stable shared-slice projection" + b"\n"
        + rb"machine scan_steps(steps: @[Step], pos: u64) -> u8" + b"\n"
        + rb"    requires pos < steps.length" + b"\n"
        + rb"    terminates by steps.length - pos" + b"\n"
        + rb"{" + b"\n"
        + rb"    let step: Step = steps[pos];" + b"\n"
        + rb"    let last: bool = pos + 1u64 == steps.length;" + b"\n"
        + rb"    transition {" + b"\n"
        + rb"        step.is_case && (pos == 0u64 || last || steps[pos - 1u64].is_case) -> 0u8," + b"\n"
        + rb"        step.is_case -> scan_steps(steps, pos + 1u64)," + b"\n"
        + rb"        !last -> scan_steps(steps, pos + 1u64)," + b"\n"
        + rb"        _ -> step.kind" + b"\n"
        + rb"    }" + b"\n"
        + rb"}" + b"\n"
        + rb"// 2b. Modus tollens on negated conjunction with slice.length != 0" + b"\n"
        + rb"machine pick_index(expected: @[u64], indices: @[u64], idx: u64) -> u64" + b"\n"
        + rb"    requires idx <= expected.length" + b"\n"
        + rb"{" + b"\n"
        + rb"    transition {" + b"\n"
        + rb"        idx == expected.length -> 0u64," + b"\n"
        + rb"        indices.length != 0u64 && idx >= indices.length -> 0u64," + b"\n"
        + rb"        _ -> match indices.length == 0u64 {" + b"\n"
        + rb"            true -> idx + 1u64," + b"\n"
        + rb"            false -> indices[idx]" + b"\n"
        + rb"        }" + b"\n"
        + rb"    }" + b"\n"
        + rb"}" + b"\n"
        + rb"// 2c. Modus tollens on positive disjunction (`a == 0 || b < s.length`)" + b"\n"
        + rb"machine pick_disj(s: @[u8], a: u64, b: u64) -> u8 {" + b"\n"
        + rb"    match a == 0u64 || b < s.length {" + b"\n"
        + rb"        true -> match a == 0u64 { false -> s[b], true -> 0u8 }," + b"\n"
        + rb"        false -> 0u8" + b"\n"
        + rb"    }" + b"\n"
        + rb"}" + b"\n"
        + rb"// 3. Boolean record-field & parameter entry contracts (`requires stream.finished`)" + b"\n"
        + rb"machine use_finished(stream: @Stream) -> u8 requires stream.finished { 11u8 }" + b"\n"
        + rb"machine forward_finished(stream: @Stream) -> u8 requires stream.finished { use_finished(stream) }" + b"\n"
        + rb"machine guard_finished(stream: @Stream) -> u8 {" + b"\n"
        + rb"    match stream.finished { true -> forward_finished(stream), false -> 0u8 }" + b"\n"
        + rb"}" + b"\n"
        + rb"machine need_unfinished(stream: @Stream) -> u8 requires !stream.finished { 5u8 }" + b"\n"
        + rb"machine need_flag(ok: bool) -> u8 requires ok { 4u8 }" + b"\n"
        + rb"machine main() -> u8 reaches none {" + b"\n"
        + rb"    let a: u8 = test_zero_values();" + b"\n"
        + rb"    let steps: [Step; 3] = [Step { is_case: false, kind: 1u8 }, Step { is_case: true, kind: 2u8 }, Step { is_case: false, kind: 7u8 }];" + b"\n"
        + rb"    let b: u8 = scan_steps(@steps[0u64..3u64], 0u64);" + b"\n"
        + rb"    let exp: [u64; 2] = [1u64, 2u64];" + b"\n"
        + rb"    let idxs: [u64; 2] = [3u64, 5u64];" + b"\n"
        + rb"    let c: u64 = pick_index(@exp[0u64..2u64], @idxs[0u64..2u64], 1u64);" + b"\n"
        + rb"    let bytes: [u8; 2] = [1u8, 6u8];" + b"\n"
        + rb"    let d: u8 = pick_disj(@bytes[0u64..2u64], 1u64, 1u64);" + b"\n"
        + rb"    let st_done: Stream = Stream { finished: true, token_len: 2u64 };" + b"\n"
        + rb"    let e: u8 = forward_finished(@st_done);" + b"\n"
        + rb"    let f: u8 = guard_finished(@st_done);" + b"\n"
        + rb"    let st_zero: Stream = zero_value::<Stream>();" + b"\n"
        + rb"    let g: u8 = need_unfinished(@st_zero);" + b"\n"
        + rb"    let h: u8 = need_flag(true);" + b"\n"
        + rb"    // a=10, b=7, c=5, d=6, e=11, f=11, g=5, h=4" + b"\n"
        + rb"    match a == 10u8 && b == 7u8 && c == 5u64 && d == 6u8 && e == 11u8 && f == 11u8 && g == 5u8 && h == 4u8 {" + b"\n"
        + rb"        true -> 42u8," + b"\n"
        + rb"        false -> 1u8" + b"\n"
        + rb"    }" + b"\n"
        + rb"}"
    )

    def neg_case(name, src, code, marker):
        pkt = application_packet(src.decode())
        arena_len = int.from_bytes(pkt[32:36], "little")
        arena = pkt[len(pkt) - arena_len:]
        off = arena.index(marker)
        return (name, pkt, (code, off))

    neg_cases = [
        neg_case(
            "zero-value-type-mismatch-refused",
            rb"machine bad() -> u32 { let x: u32 = zero_value::<u64>(); x }" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            1,
            b"zero_value::<u64>()",
        ),
        neg_case(
            "zero-value-ref-refused",
            rb"data Boxed [copy] { v: u64; }" + b"\n"
            + rb"machine take_ref(r: @Boxed) -> u64 { r.v }" + b"\n"
            + rb"machine bad() -> u64 { take_ref(zero_value::<@Boxed>()) }" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            1,
            b"zero_value::<@Boxed>()",
        ),
        neg_case(
            "zero-value-slice-refused",
            rb"machine bad() -> u64 { let s: @[u8] = zero_value::<@[u8]>(); s.length }" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            1,
            b"zero_value::<@[u8]>()",
        ),
        neg_case(
            "zero-value-record-with-requires-refused",
            rb"data Bounded [copy] requires v <= 10u64 { v: u64; }" + b"\n"
            + rb"machine bad() -> u64 { let b: Bounded = zero_value::<Bounded>(); b.v }" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            1,
            b"zero_value::<Bounded>()",
        ),
        neg_case(
            "zero-value-array-of-requires-record-refused",
            rb"data Bounded [copy] requires v <= 10u64 { v: u64; }" + b"\n"
            + rb"machine bad() -> u64 { let a: [Bounded; 2] = zero_value::<[Bounded; 2]>(); a[0u64].v }" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            1,
            b"zero_value::<[Bounded; 2]>()",
        ),
        neg_case(
            "modus-tollens-wrong-polarity-and-refused",
            rb"machine bad(indices: @[u64], idx: u64) -> u64 {" + b"\n"
            + rb"    transition {" + b"\n"
            + rb"        indices.length != 0u64 && idx >= indices.length -> 0u64," + b"\n"
            + rb"        _ -> match indices.length == 0u64 { true -> indices[idx], false -> 0u64 }" + b"\n"
            + rb"    }" + b"\n"
            + rb"}" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"indices[idx]",
        ),
        neg_case(
            "modus-tollens-unproved-conjunct-refused",
            rb"machine bad(s: @[u8], a: u64, b: u64) -> u8 {" + b"\n"
            + rb"    transition { a != 0u64 && b >= s.length -> 0u8, _ -> s[b] }" + b"\n"
            + rb"}" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"s[b]",
        ),
        neg_case(
            "modus-tollens-or-without-negation-refused",
            rb"machine bad(s: @[u8], a: u64, b: u64) -> u8 {" + b"\n"
            + rb"    match a == 0u64 || b < s.length { true -> s[b], false -> 0u8 }" + b"\n"
            + rb"}" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"s[b]",
        ),
        neg_case(
            "bool-entry-field-unproved-refused",
            rb"data Stream [copy] { finished: bool; }" + b"\n"
            + rb"machine need_done(s: @Stream) -> u8 requires s.finished { 1u8 }" + b"\n"
            + rb"machine bad(s: @Stream) -> u8 { need_done(s) }" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"need_done(s)",
        ),
        neg_case(
            "bool-entry-field-wrong-polarity-refused",
            rb"data Stream [copy] { finished: bool; }" + b"\n"
            + rb"machine need_done(s: @Stream) -> u8 requires s.finished { 1u8 }" + b"\n"
            + rb"machine bad(s: @Stream) -> u8 { match s.finished { false -> need_done(s), true -> 0u8 } }" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"need_done(s)",
        ),
        neg_case(
            "bool-entry-field-mut-local-refused",
            rb"data Stream [copy] { finished: bool; }" + b"\n"
            + rb"machine need_done(s: @Stream) -> u8 requires s.finished { 1u8 }" + b"\n"
            + rb"machine bad() -> u8 { mutable st: Stream = Stream { finished: true }; need_done(@st) }" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"need_done(@st)",
        ),
    ]

    return (
        [
            ("zero-value-modus-tollens-and-bool-entry",
             application_packet(pos_src.decode()), 42),
        ],
        neg_cases,
    )


def subrange_exit_stable_call_and_affine_slice_borrow_cases():
    """PR #97:
    1. Slice-subrange and descriptor exit-bound forwarding in
       prove_result_param_upper, prove_result_field_param_upper, and
       prove_result_nested_field_param_upper.
    2. Stable-call arguments under stable_only == 1 in prove_call_bounds
       (all inner call arguments must themselves be stable_bound_argument).
    3. Shared borrows of affine record slice elements (@facts[i]) without
       weakening copy/mutable-borrow/value-read/OOB checks.
    """
    from compiler_cases import application_packet
    pos_src = b"""machine main() -> u8 {
    mutable nums: [u64; 4] = [3u64, 5u64, 7u64, 9u64];
    let r1: CountRec = scan_mut_subrange(@mutable nums[0..4], 3u64);
    let r1t: CountRec = scan_mut_subrange_transfer(@mutable nums[0..4], 3u64);
    let r2: u64 = count_subrange(@nums[0..4], 3u64);
    let r3: u64 = count_mid(@nums[0..4], 1u64, 3u64);
    let r4: u64 = count_strict(@nums[0..4], 3u64);
    let r5: u64 = count_desc_order(@nums[0..4], 5u64);

    let kinds: [u8; 4] = [1u8, 2u8, 3u8, 4u8];
    let p1: bool = check_pattern(@kinds[0..4], 0u64);
    let p2: bool = check_nested_pattern(@kinds[0..4], 0u64);

    let facts: [AffineFact; 2] = zero_value::<[AffineFact; 2]>();
    let pair_sum: u64 = lookup_pair(@facts[0..2], 0u64, 1u64);

    let ok: bool = r1.count == 3u64 && r1t.count == 3u64 && r2 == 3u64 && r3 == 2u64 &&
        r4 == 2u64 && r5 == 4u64 && p1 && p2 && pair_sum == 0u64;
    match ok {
        true -> 42u8,
        false -> 1u8
    }
}

data CountRec [copy] {
    count: u64;
}

data AffineFact {
    tag: u64;
    value: u64;
}

machine scan_slice(rows: @mutable [u64]) -> CountRec
    ensures result.count <= rows.length
{
    CountRec { count: rows.length }
}

machine scan_mut_subrange(rows: @mutable [u64], len: u64) -> CountRec
    requires len <= rows.length
    ensures result.count <= len
{
    scan_slice(@mutable rows[0..len])
}

machine scan_mut_subrange_transfer(rows: @mutable [u64], len: u64) -> CountRec
    requires len <= rows.length
    ensures result.count <= len
{
    transition len == 0u64 {
        true -> CountRec { count: 0u64 },
        false -> inner(@mutable rows[0..len])
    }

    machine inner(sub: @mutable [u64]) -> CountRec
        ensures result.count <= sub.length
    {
        CountRec { count: sub.length }
    }
}

machine count_slice(rows: @[u64]) -> u64
    ensures result <= rows.length
{
    rows.length
}

machine count_subrange(rows: @[u64], len: u64) -> u64
    requires len <= rows.length
    ensures result <= len
{
    count_slice(@rows[0..len])
}

machine count_mid(rows: @[u64], start: u64, end: u64) -> u64
    requires start <= end, end <= rows.length
    ensures result <= end, result <= rows.length
{
    count_slice(@rows[start..end])
}

machine count_strict_slice(rows: @[u64]) -> u64
    requires rows.length > 0u64
    ensures result < rows.length
{
    rows.length - 1u64
}

machine count_strict(rows: @[u64], cap: u64) -> u64
    requires rows.length >= 3u64, cap >= 3u64
    ensures result < cap
{
    count_strict_slice(@rows[0..3u64])
}

machine count_desc_order(rows: @[u64], cap: u64) -> u64
    requires rows.length <= cap
    ensures result <= cap
{
    count_slice(rows)
}

machine following(kinds: @[u8], index: u64) -> u64
    ensures result <= kinds.length
{
    match index < kinds.length {
        true -> index + 1u64,
        false -> kinds.length
    }
}

machine code_is(kinds: @[u8], index: u64, expected: u8) -> bool {
    match index < kinds.length {
        true -> kinds[index] == expected,
        false -> false
    }
}

machine scan_tail(kinds: @[u8], index: u64, flag: bool) -> bool
    requires index <= kinds.length
{
    flag && index <= kinds.length
}

machine check_pattern(kinds: @[u8], start: u64) -> bool
    requires start <= kinds.length
{
    let sep: u64 = following(kinds, start);
    code_is(kinds, start, 1u8) && scan_tail(kinds, following(kinds, sep), true)
}

machine check_nested_pattern(kinds: @[u8], start: u64) -> bool
    requires start <= kinds.length
{
    code_is(kinds, start, 1u8) && scan_tail(kinds, following(kinds, following(kinds, start)), true)
}

machine read_fact_sum(a: @AffineFact, b: @AffineFact) -> u64 {
    a.tag ^ b.value
}

machine lookup_pair(facts: @[AffineFact], i: u64, j: u64) -> u64
    requires i < facts.length, j < facts.length
{
    read_fact_sum(@facts[i], @facts[j])
}
"""

    def neg_case(name, src, code, marker):
        pkt = application_packet(src.decode())
        arena_len = int.from_bytes(pkt[32:36], "little")
        arena = pkt[len(pkt) - arena_len:]
        off = arena.index(marker)
        return (name, pkt, (code, off))

    neg_cases = [
        neg_case(
            "subrange-exit-end-exceeds-param",
            b"""machine main() -> u8 { 42u8 }
data CountRec [copy] { count: u64; }
machine scan_slice(rows: @mutable [u64]) -> CountRec
    ensures result.count <= rows.length
{
    CountRec { count: rows.length }
}
machine bad(rows: @mutable [u64], len: u64, cap: u64) -> CountRec
    requires len <= rows.length
    ensures result.count <= cap
{
    scan_slice(@mutable rows[0..len])
}
""",
            2,
            b"ensures result.count <= cap",
        ),
        neg_case(
            "subrange-transfer-end-exceeds-param",
            b"""machine main() -> u8 { 42u8 }
data CountRec [copy] { count: u64; }
machine bad(rows: @mutable [u64], len: u64, cap: u64) -> CountRec
    requires len <= rows.length
    ensures result.count <= cap
{
    transition len == 0u64 {
        true -> CountRec { count: 0u64 },
        false -> inner(@mutable rows[0..len])
    }
    machine inner(sub: @mutable [u64]) -> CountRec
        ensures result.count <= sub.length
    {
        CountRec { count: sub.length }
    }
}
""",
            2,
            b"ensures result.count <= cap",
        ),
        neg_case(
            "subrange-exit-strict-from-inclusive",
            b"""machine main() -> u8 { 42u8 }
data CountRec [copy] { count: u64; }
machine scan_slice(rows: @mutable [u64]) -> CountRec
    ensures result.count <= rows.length
{
    CountRec { count: rows.length }
}
machine bad(rows: @mutable [u64], len: u64) -> CountRec
    requires len <= rows.length, len > 0u64
    ensures result.count < len
{
    scan_slice(@mutable rows[0..len])
}
""",
            2,
            b"ensures result.count < len",
        ),
        neg_case(
            "subrange-bare-exit-unproved",
            b"""machine main() -> u8 { 42u8 }
machine count_slice(rows: @[u64]) -> u64
    ensures result <= rows.length
{
    rows.length
}
machine bad(rows: @[u64], len: u64, cap: u64) -> u64
    requires len <= rows.length
    ensures result <= cap
{
    count_slice(@rows[0..len])
}
""",
            2,
            b"ensures result <= cap",
        ),
        neg_case(
            "stable-call-missing-ensures",
            b"""machine main() -> u8 { 42u8 }
machine bad_step(kinds: @[u8], index: u64) -> u64 {
    index
}
machine scan_tail(kinds: @[u8], index: u64) -> bool
    requires index <= kinds.length
{
    index <= kinds.length
}
machine bad(kinds: @[u8], start: u64) -> bool
    requires start <= kinds.length
{
    start <= kinds.length && scan_tail(kinds, bad_step(kinds, start))
}
""",
            2,
            b"scan_tail(kinds, bad_step",
        ),
        neg_case(
            "stable-call-mutable-inner-arg",
            b"""machine main() -> u8 { 42u8 }
machine bump(x: @mutable u64) -> u64 {
    $x = 100u64;
    0u64
}
machine id_upper(n: u64) -> u64
    ensures result <= n
{
    n
}
machine target(a: u64, b: u64, limit: u64) -> u64
    requires b <= limit
{
    b
}
machine bad(limit: u64) -> u64
    requires limit >= 1u64
{
    mutable x: u64 = 1u64;
    target(bump(@mutable x), id_upper(x), limit)
}
""",
            2,
            b"target(bump(@mutable x)",
        ),
        neg_case(
            "stable-call-unsatisfied-strict",
            b"""machine main() -> u8 { 42u8 }
machine following(kinds: @[u8], index: u64) -> u64
    ensures result <= kinds.length
{
    match index < kinds.length {
        true -> index + 1u64,
        false -> kinds.length
    }
}
machine scan_strict(kinds: @[u8], index: u64) -> bool
    requires index < kinds.length
{
    kinds[index] == 0u8
}
machine bad(kinds: @[u8], start: u64) -> bool
    requires start <= kinds.length
{
    start <= kinds.length && scan_strict(kinds, following(kinds, start))
}
""",
            2,
            b"scan_strict(kinds, following",
        ),
        neg_case(
            "affine-slice-value-copy-refused",
            b"""machine main() -> u8 { 42u8 }
data AffineFact { tag: u64; }
machine bad(facts: @[AffineFact], i: u64) -> u64
    requires i < facts.length
{
    let copied: AffineFact = facts[i];
    copied.tag
}
""",
            2,
            b"facts[i]",
        ),
        neg_case(
            "affine-slice-element-write-refused",
            b"""machine main() -> u8 { 42u8 }
data AffineFact { tag: u64; }
machine bad(facts: @mutable [AffineFact], i: u64) -> u64
    requires i < facts.length
{
    facts[i] = zero_value::<AffineFact>();
    0u64
}
""",
            2,
            b"facts[i]",
        ),
        neg_case(
            "affine-slice-mut-borrow-refused",
            b"""machine main() -> u8 { 42u8 }
data AffineFact { tag: u64; }
machine touch(a: @mutable AffineFact) -> u64 {
    a.tag
}
machine bad(facts: @mutable [AffineFact], i: u64) -> u64
    requires i < facts.length
{
    touch(@mutable facts[i])
}
""",
            2,
            b"facts[i]",
        ),
        neg_case(
            "affine-slice-oob-shared-borrow-refused",
            b"""machine main() -> u8 { 42u8 }
data AffineFact { tag: u64; }
machine read_tag(a: @AffineFact) -> u64 {
    a.tag
}
machine bad(facts: @[AffineFact], i: u64) -> u64
    requires i <= facts.length
{
    read_tag(@facts[i])
}
""",
            2,
            b"facts[i]",
        ),
    ]

    return (
        [
            ("subrange-exit-stable-call-and-affine-slice-borrow",
             application_packet(pos_src.decode()), 42),
        ],
        neg_cases,
    )


def subrange_lower_local_slice_and_monotone_extent_cases():
    """PR #98:
    1. Subrange length lower bounds in prove_call_bounds (`0..end` against
       `bound.minimum`/`bound.maximum`, and `start < end` for `>= 1`).
    2. Immutable local slice subrange unfolding in prove_actual_slice_index,
       prove_call_bounds::forward, and stable_bound_argument::local_slice.
    3. Monotone binary-sum SliceExtent transfer via slice_term_monotone_sum
       (e.g. `bytes_span_eq` calling `loop_eq` under `a_len == b_len`).
    """
    from compiler_cases import application_packet
    pos_src = b"""machine main() -> u8 {
    mutable nums: [u64; 4] = [10u64, 20u64, 30u64, 40u64];
    let s1: u64 = call_nonempty(@mutable nums[0..4], 3u64);
    let s2: u64 = call_min2(@nums[0..4], 2u64);
    let s3: u64 = call_mid(@nums[0..4], 1u64, 3u64);

    let st: Stream = Stream {
        kinds: [1u8, 2u8, 3u8, 4u8, 5u8, 6u8, 7u8, 8u8],
        token_len: 5u64
    };
    let k1: u64 = match st.token_len == 5u64 {
        true -> check_local_slice(@st, 1u64, 4u64),
        false -> 0u64
    };

    let pool: [u8; 8] = [1u8, 2u8, 3u8, 1u8, 2u8, 3u8, 9u8, 9u8];
    let e1: bool = bytes_span_eq(@pool[0..8], 0u64, 3u64, 3u64, 3u64);
    let e2: bool = bytes_span_eq(@pool[0..8], 0u64, 3u64, 5u64, 3u64);
    let e3: bool = monotone_shrink(@pool[0..8], 0u64, 3u64, 2u64);

    let ok: bool = s1 == 3u64 && s2 == 2u64 && s3 == 2u64 &&
        k1 == 4u64 && e1 && !e2 && e3;
    match ok {
        true -> 42u8,
        false -> 1u8
    }
}

data Stream [copy] {
    kinds: [u8; 8];
    token_len: u64;
}

machine scan_mut(rows: @mutable [u64]) -> u64
    requires rows.length > 0u64
{
    rows.length
}

machine call_nonempty(rows: @mutable [u64], len: u64) -> u64
    requires len <= rows.length
{
    transition len == 0u64 {
        true -> 0u64,
        false -> scan_mut(@mutable rows[0u64..len])
    }
}

machine scan_min2(rows: @[u64]) -> u64
    requires rows.length >= 2u64
{
    rows.length
}

machine call_min2(rows: @[u64], len: u64) -> u64
    requires len <= rows.length, len >= 2u64
{
    scan_min2(@rows[0u64..len])
}

machine scan_shared(rows: @[u64]) -> u64
    requires rows.length > 0u64
{
    rows.length
}

machine call_mid(rows: @[u64], start: u64, end: u64) -> u64
    requires start < end, end <= rows.length
{
    scan_shared(@rows[start..end])
}

machine following(kinds: @[u8], index: u64) -> u64
    ensures result <= kinds.length
{
    match index < kinds.length {
        true -> index + 1u64,
        false -> kinds.length
    }
}

machine next_sem(kinds: @[u8], start: u64) -> u64
    requires start <= kinds.length
    ensures result <= kinds.length
{
    start
}

machine need_nonempty_u8(kinds: @[u8]) -> u64
    requires kinds.length > 0u64
{
    kinds.length
}

machine scan_tail(kinds: @[u8], index: u64) -> bool
    requires index <= kinds.length
{
    index <= kinds.length
}

machine check_local_slice(stream: @Stream, start: u64, end: u64) -> u64
    requires start <= end && end <= stream.token_len && stream.token_len <= 8u64 && end > 0u64
{
    let kinds: @[u8] = @stream.kinds[0u64..end];
    let first: u64 = next_sem(kinds, start);
    let n: u64 = need_nonempty_u8(kinds);
    match start <= end && scan_tail(kinds, following(kinds, first)) {
        true -> n,
        false -> 0u64
    }
}

machine loop_eq(pool: @[u8], a_start: u64, b_start: u64, span_len: u64, byte_index: u64) -> bool
    requires a_start <= pool.length
    requires span_len <= pool.length - a_start
    requires b_start <= pool.length
    requires span_len <= pool.length - b_start
    requires byte_index <= span_len
    terminates by span_len - byte_index
{
    transition byte_index < span_len {
        true ->
            match pool[a_start + byte_index] == pool[b_start + byte_index] {
                true -> loop_eq(pool, a_start, b_start, span_len, byte_index + 1u64),
                _ -> false
            },
        _ -> true
    }
}

machine bytes_span_eq(pool: @[u8], a_start: u64, a_len: u64, b_start: u64, b_len: u64) -> bool
    requires a_start <= pool.length
    requires a_len <= pool.length - a_start
    requires b_start <= pool.length
    requires b_len <= pool.length - b_start
{
    match a_len == b_len {
        false -> false,
        true -> loop_eq(pool, a_start, b_start, a_len, 0u64)
    }
}

machine monotone_shrink(pool: @[u8], start: u64, len: u64, sub_len: u64) -> bool
    requires start <= pool.length
    requires len <= pool.length - start
    requires sub_len <= len
{
    loop_eq(pool, start, start, sub_len, 0u64)
}
"""

    def neg_case(name, src, code, marker):
        pkt = application_packet(src.decode())
        arena_len = int.from_bytes(pkt[32:36], "little")
        arena = pkt[len(pkt) - arena_len:]
        off = arena.index(marker)
        return (name, pkt, (code, off))

    neg_cases = [
        neg_case(
            "subrange-lower-missing-nonzero-refused",
            b"""machine main() -> u8 { 42u8 }
machine scan(rows: @mutable [u64]) -> u64
    requires rows.length > 0u64
{ rows.length }
machine bad(rows: @mutable [u64], len: u64) -> u64
    requires len <= rows.length
{
    scan(@mutable rows[0u64..len])
}
""",
            2,
            b"scan(@mutable rows[0u64..len])",
        ),
        neg_case(
            "subrange-lower-nonzero-start-refused",
            b"""machine main() -> u8 { 42u8 }
machine scan(rows: @[u64]) -> u64
    requires rows.length > 0u64
{ rows.length }
machine bad(rows: @[u64], len: u64) -> u64
    requires len >= 1u64, len <= rows.length
{
    scan(@rows[1u64..len])
}
""",
            2,
            b"scan(@rows[1u64..len])",
        ),
        neg_case(
            "subrange-lower-mid-not-strict-refused",
            b"""machine main() -> u8 { 42u8 }
machine scan(rows: @[u64]) -> u64
    requires rows.length > 0u64
{ rows.length }
machine bad(rows: @[u64], start: u64, end: u64) -> u64
    requires start <= end, end <= rows.length
{
    scan(@rows[start..end])
}
""",
            2,
            b"scan(@rows[start..end])",
        ),
        neg_case(
            "local-slice-subrange-start-exceeds-end-refused",
            b"""machine main() -> u8 { 42u8 }
data Stream [copy] { kinds: [u8; 8]; token_len: u64; }
machine next_sem(kinds: @[u8], start: u64) -> u64
    requires start <= kinds.length
{ start }
machine bad(stream: @Stream, start: u64, end: u64) -> u64
    requires end <= stream.token_len && stream.token_len <= 8u64
{
    let kinds: @[u8] = @stream.kinds[0u64..end];
    next_sem(kinds, start)
}
""",
            2,
            b"next_sem(kinds, start)",
        ),
        neg_case(
            "local-slice-subrange-strict-unproved-refused",
            b"""machine main() -> u8 { 42u8 }
data Stream [copy] { kinds: [u8; 8]; token_len: u64; }
machine read_at(kinds: @[u8], start: u64) -> u8
    requires start < kinds.length
{ kinds[start] }
machine bad(stream: @Stream, start: u64, end: u64) -> u8
    requires start <= end && end <= stream.token_len && stream.token_len <= 8u64
{
    let kinds: @[u8] = @stream.kinds[0u64..end];
    read_at(kinds, start)
}
""",
            2,
            b"read_at(kinds, start)",
        ),
        neg_case(
            "local-slice-subrange-nonempty-unproved-refused",
            b"""machine main() -> u8 { 42u8 }
data Stream [copy] { kinds: [u8; 8]; token_len: u64; }
machine need_nonempty(kinds: @[u8]) -> u64
    requires kinds.length > 0u64
{ kinds.length }
machine bad(stream: @Stream, end: u64) -> u64
    requires end <= stream.token_len && stream.token_len <= 8u64
{
    let kinds: @[u8] = @stream.kinds[0u64..end];
    need_nonempty(kinds)
}
""",
            2,
            b"need_nonempty(kinds)",
        ),
        neg_case(
            "monotone-extent-missing-eq-refused",
            b"""machine main() -> u8 { 42u8 }
machine loop_eq(pool: @[u8], a_start: u64, b_start: u64, span_len: u64) -> bool
    requires a_start <= pool.length, span_len <= pool.length - a_start,
             b_start <= pool.length, span_len <= pool.length - b_start
{ true }
machine bad(pool: @[u8], a_start: u64, a_len: u64, b_start: u64, b_len: u64) -> bool
    requires a_start <= pool.length, a_len <= pool.length - a_start,
             b_start <= pool.length, b_len <= pool.length - b_start
{
    loop_eq(pool, a_start, b_start, a_len)
}
""",
            2,
            b"loop_eq(pool, a_start, b_start, a_len)",
        ),
        neg_case(
            "monotone-extent-wrong-direction-refused",
            b"""machine main() -> u8 { 42u8 }
machine need_fit(pool: @[u8], start: u64, span_len: u64) -> bool
    requires start <= pool.length, span_len <= pool.length - start
{ true }
machine bad(pool: @[u8], start: u64, len: u64, big_len: u64) -> bool
    requires start <= pool.length, len <= pool.length - start, len <= big_len
{
    need_fit(pool, start, big_len)
}
""",
            2,
            b"need_fit(pool, start, big_len)",
        ),
        neg_case(
            "monotone-extent-strict-unproved-refused",
            b"""machine main() -> u8 { 42u8 }
machine need_strict(pool: @[u8], start: u64, span_len: u64) -> bool
    requires start <= pool.length, span_len < pool.length - start
{ true }
machine bad(pool: @[u8], a_start: u64, a_len: u64, b_start: u64, b_len: u64) -> bool
    requires a_start <= pool.length, a_len <= pool.length - a_start,
             b_start <= pool.length, b_len <= pool.length - b_start
{
    match a_len == b_len {
        false -> false,
        true -> need_strict(pool, b_start, a_len)
    }
}
""",
            2,
            b"need_strict(pool, b_start, a_len)",
        ),
    ]

    return (
        [
            ("subrange-lower-local-slice-and-monotone-extent",
             application_packet(pos_src.decode()), 42),
        ],
        neg_cases,
    )


def result_field_diff_and_weighted_triple_rank_cases():
    from compiler_cases import application_packet

    pos_src = b"""
data Span [copy] {
    start: u64;
    count: u64;
}

data StepOut [copy] {
    next_p: u64;
    next_d: u64;
}

machine find_span(rows: @[u64], len: u64, start: u64, end: u64, mode: u64) -> Span
    requires len <= rows.length
    ensures result.start <= len, result.count <= len - result.start
{
    transition {
        mode == 0u64 -> Span { .. },
        mode == 1u64 -> Span { start: len, .. },
        start >= len -> Span { start: len, .. },
        mode == 2u64 -> Span { start: start, count: len - start },
        mode == 3u64 -> Span { start: start, count: 1u64 },
        mode == 4u64 && end >= start && end <= len -> Span { start: start, count: end - start },
        _ -> Span { .. }
    }
}

machine find_span_slice(rows: @[u64], start: u64) -> Span
    ensures result.start <= rows.length, result.count <= rows.length - result.start
{
    match start < rows.length {
        true -> Span { start: start, count: rows.length - start },
        false -> Span { start: rows.length, .. }
    }
}

machine step_node(rem: u64, p: u64, d: u64) -> StepOut
    requires rem <= 64u64 && p <= 128u64 && d <= 128u64
    ensures result.next_p <= 128u64 && result.next_d <= 128u64
{
    let np: u64 = match p + 2u64 <= 128u64 { true -> p + 2u64, false -> 128u64 };
    let nd: u64 = match d + 1u64 <= 128u64 { true -> d + 1u64, false -> 128u64 };
    StepOut { next_p: np, next_d: nd }
}

machine triple_rank_left(rem: u64, pending: u64, described: u64, acc: u64) -> u64
    requires rem <= 64u64 && pending <= 128u64 && described <= 128u64 && acc <= 1000u64
    terminates by 257u64 * rem + pending + described
{
    match pending > 0u64 {
        true -> {
            let pop_p: u64 = pending - 1u64;
            match rem > 0u64 && pop_p == 0u64 {
                true -> {
                    let st: StepOut = step_node(rem, pop_p, described);
                    let np: u64 = st.next_p;
                    let nd: u64 = st.next_d;
                    match acc < 1000u64 {
                        true -> triple_rank_left(rem - 1u64, np, nd, acc + 1u64),
                        false -> acc
                    }
                },
                false -> triple_rank_left(rem, pop_p, described, acc)
            }
        },
        false ->
            match described > 0u64 {
                true -> triple_rank_left(rem, pending, described - 1u64, acc),
                false -> acc
            }
    }
}

machine triple_rank_grouped(rem: u64, pending: u64, described: u64, acc: u64) -> u64
    requires rem <= 64u64 && pending <= 128u64 && described <= 128u64 && acc <= 1000u64
    terminates by 257u64 * rem + (pending + described)
{
    match pending > 0u64 {
        true -> triple_rank_grouped(rem, pending - 1u64, described, acc),
        false ->
            match described > 0u64 {
                true -> triple_rank_grouped(rem, pending, described - 1u64, acc),
                false ->
                    match rem > 0u64 && acc < 1000u64 {
                        true -> triple_rank_grouped(rem - 1u64, 2u64, 1u64, acc + 1u64),
                        false -> acc
                    }
            }
    }
}

machine triple_rank_sum_entry(rem: u64, pending: u64, described: u64, acc: u64) -> u64
    requires rem <= 64u64 && pending + described <= 256u64 && acc <= 1000u64
    terminates by 257u64 * rem + pending + described
{
    match rem > 0u64 && acc < 1000u64 {
        true -> triple_rank_sum_entry(rem - 1u64, 100u64, 156u64, acc + 1u64),
        false -> acc
    }
}

machine main() -> u8 {
    let rows: [u64; 6] = [1u64, 2u64, 3u64, 4u64, 5u64, 6u64];
    let s0: Span = find_span(@rows[0..6], 6u64, 2u64, 5u64, 0u64);
    let s1: Span = find_span(@rows[0..6], 6u64, 2u64, 5u64, 1u64);
    let s2: Span = find_span(@rows[0..6], 6u64, 2u64, 5u64, 2u64);
    let s3: Span = find_span(@rows[0..6], 6u64, 2u64, 5u64, 3u64);
    let s4: Span = find_span(@rows[0..6], 6u64, 2u64, 5u64, 4u64);
    let ss: Span = find_span_slice(@rows[0..6], 1u64);
    let r1: u64 = triple_rank_left(2u64, 1u64, 1u64, 0u64);
    let r2: u64 = triple_rank_grouped(3u64, 1u64, 1u64, 0u64);
    let r3: u64 = triple_rank_sum_entry(2u64, 100u64, 156u64, 0u64);
    match s0.count == 0u64 && s1.start == 6u64 && s2.count == 4u64 && s3.count == 1u64 &&
        s4.count == 3u64 && ss.count == 5u64 && r1 == 2u64 && r2 == 3u64 && r3 == 2u64 {
        true -> 42u8,
        false -> 1u8
    }
}
"""

    def neg_case(name, src, code, marker):
        pkt = application_packet(src.decode())
        arena_len = int.from_bytes(pkt[32:36], "little")
        arena = pkt[len(pkt) - arena_len:]
        off = arena.index(marker)
        return (name, pkt, (code, off))

    neg_cases = [
        neg_case(
            "result-field-diff-unproved-start-refused",
            b"""machine main() -> u8 { 42u8 }
data Span [copy] { start: u64; count: u64; }
machine bad(len: u64, start: u64) -> Span
    ensures result.count <= len - result.start
{
    Span { start: start, count: 0u64 }
}
""",
            2,
            b"ensures result.count <= len - result.start",
        ),
        neg_case(
            "result-field-diff-count-two-from-lt-refused",
            b"""machine main() -> u8 { 42u8 }
data Span [copy] { start: u64; count: u64; }
machine bad(len: u64, start: u64) -> Span
    requires start < len
    ensures result.count <= len - result.start
{
    Span { start: start, count: 2u64 }
}
""",
            2,
            b"ensures result.count <= len - result.start",
        ),
        neg_case(
            "result-field-diff-sub-unbounded-left-refused",
            b"""machine main() -> u8 { 42u8 }
data Span [copy] { start: u64; count: u64; }
machine bad(len: u64, start: u64, end: u64) -> Span
    requires start <= len && start <= end
    ensures result.count <= len - result.start
{
    Span { start: start, count: end - start }
}
""",
            2,
            b"ensures result.count <= len - result.start",
        ),
        neg_case(
            "result-field-diff-strict-from-incl-refused",
            b"""machine main() -> u8 { 42u8 }
data Span [copy] { start: u64; count: u64; }
machine bad(len: u64, start: u64) -> Span
    requires start < len
    ensures result.count < len - result.start
{
    Span { start: start, count: len - start }
}
""",
            2,
            b"ensures result.count < len - result.start",
        ),
        neg_case(
            "weighted-triple-entry-sum-overflow-refused",
            b"""machine main() -> u8 { 42u8 }
machine bad(rem: u16, p: u16, d: u16) -> u16
    requires rem <= 255u16 && p <= 129u16 && d <= 128u16
    terminates by 257u16 * rem + p + d
{
    match p > 0u16 {
        true -> bad(rem, p - 1u16, d),
        false -> 0u16
    }
}
""",
            1,
            b"machine bad(rem: u16",
        ),
        neg_case(
            "weighted-triple-call-bc-exceeds-weight-refused",
            b"""machine main() -> u8 { 42u8 }
machine bad(rem: u64, p: u64, d: u64) -> u64
    requires rem <= 64u64 && p <= 128u64 && d <= 128u64
    terminates by 257u64 * rem + p + d
{
    match rem > 0u64 {
        true -> bad(rem - 1u64, 129u64, 128u64),
        false -> 0u64
    }
}
""",
            2,
            b"bad(rem - 1u64, 129u64, 128u64)",
        ),
        neg_case(
            "weighted-triple-call-b-dec-c-inc-refused",
            b"""machine main() -> u8 { 42u8 }
machine bad(rem: u64, p: u64, d: u64) -> u64
    requires rem <= 64u64 && p <= 128u64 && d <= 128u64
    terminates by 257u64 * rem + p + d
{
    match p > 0u64 && d < 128u64 {
        true -> bad(rem, p - 1u64, d + 1u64),
        false -> 0u64
    }
}
""",
            2,
            b"bad(rem, p - 1u64, d + 1u64)",
        ),
        neg_case(
            "weighted-triple-call-all-equal-refused",
            b"""machine main() -> u8 { 42u8 }
machine bad(rem: u64, p: u64, d: u64) -> u64
    requires rem <= 64u64 && p <= 128u64 && d <= 128u64
    terminates by 257u64 * rem + p + d
{
    bad(rem, p, d)
}
""",
            2,
            b"bad(rem, p, d)",
        ),
        neg_case(
            "weighted-triple-call-a-inc-refused",
            b"""machine main() -> u8 { 42u8 }
machine bad(rem: u64, p: u64, d: u64) -> u64
    requires rem <= 64u64 && p <= 128u64 && d <= 128u64
    terminates by 257u64 * rem + p + d
{
    match rem < 64u64 && p > 0u64 {
        true -> bad(rem + 1u64, p - 1u64, d),
        false -> 0u64
    }
}
""",
            2,
            b"bad(rem + 1u64, p - 1u64, d)",
        ),
    ]

    return (
        [
            ("result-field-diff-and-weighted-triple-rank",
             application_packet(pos_src.decode()), 42),
        ],
        neg_cases,
    )


def shifted_guard_succ_slice_index_and_shared_record_extent_cases():
    from compiler_cases import application_packet

    pos_src = b"""
data SliceSpan [copy] {
    start: u64;
    len: u64;
}

machine part(edges: @[u64], first: u64, end: u64) -> u64
    requires first <= end && end <= edges.length
{
    first + (end - first)
}

machine shifted_last(edges: @[u64], len: u64, start: u64) -> u64
    requires len <= edges.length && len > 0u64 && start <= len - 1u64
{
    let last: u64 = len - 1u64;
    transition {
        start + 1u64 < last -> {
            let after_pair: u64 = start + 2u64;
            part(edges, after_pair, last)
        },
        _ -> 0u64
    }
}

machine succ_mid_index(starts: @[u64], value: u64, count: u64) -> u64
    requires value <= count && count < starts.length
{
    match value == count {
        true -> 0u64,
        false -> {
            let s: u64 = starts[value];
            let e: u64 = starts[value + 1u64];
            match s <= e { true -> e - s, false -> 0u64 }
        }
    }
}

machine succ_mid_guarded(starts: @[u64], value: u64, count: u64) -> u64
    requires value <= count
{
    match count < starts.length && value != count {
        true -> starts[value + 1u64],
        false -> 0u64
    }
}

machine span_edge(pool: @[u8], start: u64, len: u64) -> u8
    requires start <= pool.length
    requires len <= pool.length - start
{
    match len > 0u64 && start < pool.length {
        true -> pool[start],
        false -> 0u8
    }
}

machine shared_span_inner(span: @SliceSpan, pool: @[u8]) -> u8
    requires span.start <= pool.length
    requires span.len <= pool.length - span.start
{
    span_edge(pool, span.start, span.len)
}

machine shared_span_forward(span: @SliceSpan, pool: @[u8]) -> u8
    requires span.start <= pool.length
    requires span.len <= pool.length - span.start
{
    let first: u8 = match span.start < pool.length {
        true -> pool[span.start],
        false -> 0u8
    };
    let second: u8 = shared_span_inner(span, pool);
    match first == second { true -> first, false -> 0u8 }
}

machine shared_span_from_local(pool: @[u8], s: u64, n: u64) -> u8 {
    let rec: SliceSpan = SliceSpan { start: s, len: n };
    match rec.start <= pool.length && rec.len <= pool.length - rec.start {
        true -> shared_span_forward(@rec, pool),
        false -> 0u8
    }
}

machine main() -> u8 {
    let edges: [u64; 6] = [10u64, 20u64, 30u64, 40u64, 50u64, 60u64];
    let starts: [u64; 4] = [2u64, 5u64, 9u64, 14u64];
    let pool: [u8; 4] = [7u8, 11u8, 13u8, 17u8];
    let a: u64 = shifted_last(@edges[0..6], 6u64, 1u64);
    let b: u64 = succ_mid_index(@starts[0..4], 1u64, 3u64);
    let c: u64 = succ_mid_guarded(@starts[0..4], 0u64, 2u64);
    let d: u8 = shared_span_from_local(@pool[0..4], 2u64, 2u64);
    let e: u8 = shared_span_from_local(@pool[0..4], 1u64, 2u64);
    match a == 5u64 && b == 4u64 && c == 5u64 && d == 13u8 && e == 11u8 {
        true -> 42u8,
        false -> 1u8
    }
}
"""

    def neg_case(name, src, code, marker):
        pkt = application_packet(src.decode())
        arena_len = int.from_bytes(pkt[32:36], "little")
        arena = pkt[len(pkt) - arena_len:]
        off = arena.index(marker)
        return (name, pkt, (code, off))

    neg_cases = [
        neg_case(
            "shifted-guard-order-non-strict-guard-refused",
            b"""machine main() -> u8 { 42u8 }
machine part(edges: @[u64], first: u64, end: u64) -> u64
    requires first <= end && end <= edges.length { first }
machine bad(edges: @[u64], len: u64, start: u64) -> u64
    requires len <= edges.length && len > 0u64 && start <= len - 1u64 && start <= 100u64
{
    let last: u64 = len - 1u64;
    transition {
        start + 1u64 <= last -> {
            let after_pair: u64 = start + 2u64;
            part(edges, after_pair, last)
        },
        _ -> 0u64
    }
}
""",
            2,
            b"part(edges, after_pair, last)",
        ),
        neg_case(
            "shifted-guard-order-plus-three-refused",
            b"""machine main() -> u8 { 42u8 }
machine part(edges: @[u64], first: u64, end: u64) -> u64
    requires first <= end && end <= edges.length { first }
machine bad(edges: @[u64], len: u64, start: u64) -> u64
    requires len <= edges.length && len > 0u64 && start <= len - 1u64 && start <= 100u64
{
    let last: u64 = len - 1u64;
    transition {
        start + 1u64 < last -> {
            let too_far: u64 = start + 3u64;
            part(edges, too_far, last)
        },
        _ -> 0u64
    }
}
""",
            2,
            b"part(edges, too_far, last)",
        ),
        neg_case(
            "shifted-guard-order-strict-needed-refused",
            b"""machine main() -> u8 { 42u8 }
machine part(edges: @[u64], first: u64, end: u64) -> u64
    requires first < end && end <= edges.length { first }
machine bad(edges: @[u64], len: u64, start: u64) -> u64
    requires len <= edges.length && len > 0u64 && start <= len - 1u64
{
    let last: u64 = len - 1u64;
    transition {
        start + 1u64 < last -> {
            let after_pair: u64 = start + 2u64;
            part(edges, after_pair, last)
        },
        _ -> 0u64
    }
}
""",
            2,
            b"part(edges, after_pair, last)",
        ),
        neg_case(
            "succ-slice-index-mid-not-strict-len-refused",
            b"""machine main() -> u8 { 42u8 }
machine bad(starts: @[u64], value: u64, count: u64) -> u64
    requires value <= count && count <= starts.length
{
    match value == count {
        true -> 0u64,
        false -> starts[value + 1u64]
    }
}
""",
            2,
            b"starts[value + 1u64]",
        ),
        neg_case(
            "succ-slice-index-value-not-strict-mid-refused",
            b"""machine main() -> u8 { 42u8 }
machine bad(starts: @[u64], value: u64, count: u64) -> u64
    requires value <= count && count < starts.length && count <= 100u64
{
    starts[value + 1u64]
}
""",
            2,
            b"starts[value + 1u64]",
        ),
        neg_case(
            "succ-slice-index-plus-two-refused",
            b"""machine main() -> u8 { 42u8 }
machine bad(starts: @[u64], value: u64, count: u64) -> u64
    requires value <= count && count < starts.length && count <= 100u64
{
    match value == count {
        true -> 0u64,
        false -> starts[value + 2u64]
    }
}
""",
            2,
            b"starts[value + 2u64]",
        ),
        neg_case(
            "shared-record-extent-missing-guard-refused",
            b"""machine main() -> u8 { 42u8 }
data SliceSpan [copy] { start: u64; len: u64; }
machine inner(span: @SliceSpan, pool: @[u8]) -> u8
    requires span.start <= pool.length
    requires span.len <= pool.length - span.start
{ 0u8 }
machine bad(span: @SliceSpan, pool: @[u8]) -> u8
    requires span.start <= pool.length
{
    inner(span, pool)
}
""",
            2,
            b"inner(span, pool)",
        ),
        neg_case(
            "shared-record-extent-mutable-borrow-refused",
            b"""machine main() -> u8 { 42u8 }
data SliceSpan [copy] { start: u64; len: u64; }
machine bad(span: @mutable SliceSpan, pool: @[u8]) -> u8
    requires span.start <= pool.length
    requires span.len <= pool.length - span.start
{ 0u8 }
""",
            2,
            b"requires span.start <= pool.length",
        ),
        neg_case(
            "shared-record-extent-mut-local-borrow-refused",
            b"""machine main() -> u8 { 42u8 }
data SliceSpan [copy] { start: u64; len: u64; }
machine inner(span: @SliceSpan, pool: @[u8]) -> u8
    requires span.start <= pool.length
    requires span.len <= pool.length - span.start
{ 0u8 }
machine bad(pool: @[u8], s: u64, n: u64) -> u8 {
    mutable rec: SliceSpan = SliceSpan { start: s, len: n };
    match rec.start <= pool.length && rec.len <= pool.length - rec.start {
        true -> inner(@rec, pool),
        false -> 0u8
    }
}
""",
            2,
            b"inner(@rec, pool)",
        ),
    ]

    return (
        [
            ("shifted-guard-succ-slice-index-and-shared-record-extent",
             application_packet(pos_src.decode()), 42),
        ],
        neg_cases,
    )


def field_scalar_entry_local_subrange_index_and_result_slice_eq_cases():
    from compiler_cases import application_packet

    pos_src = rb"""data OutputCounts [copy] {
    written_count: u64;
    required_count: u64;
    count_overflow: bool;
}

machine include_row(counts: OutputCounts, capacity: u64) -> OutputCounts
    requires counts.written_count <= capacity
    ensures result.written_count <= capacity
{
    let written: u64 = match counts.written_count < capacity {
        true -> counts.written_count + 1u64,
        false -> counts.written_count
    };
    match counts.required_count == 18446744073709551615u64 {
        true -> OutputCounts {
            written_count: written,
            required_count: counts.required_count,
            count_overflow: true
        },
        false -> OutputCounts {
            written_count: written,
            required_count: counts.required_count + 1u64,
            count_overflow: counts.count_overflow
        }
    }
}

machine read_written(counts: @OutputCounts, capacity: u64) -> u64
    requires counts.written_count <= capacity
    ensures result <= capacity
{
    counts.written_count
}

machine check_local_subrange(arr: @[u8], end: u64, rest: u64) -> u64
    requires end <= arr.length
{
    let kinds: @[u8] = @arr[0u64..end];
    match rest < end && kinds[rest] == 7u8 {
        true -> 10u64,
        false -> 0u64
    }
}

machine init_pending(pending: @mutable [u32], index: u64) -> u64
    requires index <= pending.length
    terminates by pending.length - index
    ensures result == pending.length
{
    match index == pending.length {
        true -> index,
        false -> {
            pending[index] = 1u32;
            init_pending(pending, index + 1u64)
        }
    }
}

machine check_eq_len(n: u64, arr: @mutable [u32]) -> u64
    requires n <= arr.length
{
    n
}

machine init_pending_wrap(pending: @mutable [u32]) -> u64
    ensures result == pending.length
{
    init_pending(pending, 0u64)
}

machine run_pending_checks(pending: @mutable [u32]) -> u64
    ensures result == pending.length
{
    let n_pend: u64 = init_pending_wrap(pending);
    let _: u64 = check_eq_len(n_pend, pending);
    n_pend
}

machine echo_limit(x: u64, limit: u64) -> u64
    requires x <= limit
    ensures result == limit
{
    match x == limit {
        true -> x,
        false -> limit
    }
}

machine echo_limit_wrap(x: u64, limit: u64) -> u64
    requires x <= limit
    ensures result == limit
{
    echo_limit(x, limit)
}

machine check_le_cap(v: u64, cap: u64) -> u64
    requires v <= cap
{
    v
}

machine run_buf_checks(buf_slice: @[u8]) -> u64
    requires 3u64 <= buf_slice.length
{
    let c0: OutputCounts = OutputCounts {
        written_count: 0u64,
        required_count: 0u64,
        count_overflow: false
    };
    let cb1: OutputCounts = include_row(c0, buf_slice.length);
    let cb2: OutputCounts = include_row(cb1, buf_slice.length);
    let sub_hit: u64 = check_local_subrange(buf_slice, 3u64, 1u64);
    let sub_miss: u64 = check_local_subrange(buf_slice, 3u64, 2u64);
    match cb2.written_count <= 10u64 && sub_hit <= 10u64 && sub_miss <= 10u64 {
        true -> cb2.written_count + sub_hit + sub_miss,
        false -> 0u64
    }
}

machine main() -> u8 {
    let c0: OutputCounts = OutputCounts {
        written_count: 0u64,
        required_count: 0u64,
        count_overflow: false
    };
    let c1: OutputCounts = include_row(c0, 2u64);
    let c2: OutputCounts = include_row(c1, 2u64);
    let c3: OutputCounts = include_row(c2, 2u64);
    let c4: OutputCounts = include_row(c3, 18446744073709551615u64);
    let w_ref: u64 = read_written(@c2, 2u64);
    let buf: [u8; 4] = [3u8, 7u8, 9u8, 11u8];
    let buf_sum: u64 = run_buf_checks(@buf[0u64..4u64]);
    mutable pending: [u32; 5] = [0u32, 0u32, 0u32, 0u32, 0u32];
    let n_checked: u64 = run_pending_checks(@mutable pending[0u64..5u64]);
    let n_lim: u64 = check_le_cap(echo_limit_wrap(3u64, 15u64), 15u64);
    match c1.written_count == 1u64 && c2.written_count == 2u64 && c3.written_count == 2u64
        && c4.written_count == 3u64 && w_ref == 2u64 && buf_sum == 12u64
        && n_checked == 5u64 && n_lim == 15u64 {
        true -> 42u8,
        false -> 1u8
    }
}
"""

    def neg_case(name, src, code, marker):
        pkt = application_packet(src.decode())
        arena_len = int.from_bytes(pkt[32:36], "little")
        arena = pkt[len(pkt) - arena_len:]
        off = arena.index(marker)
        return (name, pkt, (code, off))

    neg_cases = [
        neg_case(
            "field-scalar-entry-unproved-call-refused",
            b"""machine main() -> u8 { 42u8 }
data OutputCounts [copy] { written_count: u64; }
machine inner(counts: OutputCounts, cap: u64) -> u64
    requires counts.written_count <= cap
{ counts.written_count }
machine bad(counts: OutputCounts, cap: u64) -> u64 {
    inner(counts, cap)
}
""",
            2,
            b"inner(counts, cap)",
        ),
        neg_case(
            "field-scalar-entry-strict-from-incl-refused",
            b"""machine main() -> u8 { 42u8 }
data OutputCounts [copy] { written_count: u64; }
machine inner(counts: OutputCounts, cap: u64) -> u64
    requires counts.written_count < cap
{ counts.written_count }
machine bad(counts: OutputCounts, cap: u64) -> u64
    requires counts.written_count <= cap
{
    inner(counts, cap)
}
""",
            2,
            b"inner(counts, cap)",
        ),
        neg_case(
            "field-scalar-entry-mutable-param-refused",
            b"""machine main() -> u8 { 42u8 }
data OutputCounts [copy] { written_count: u64; }
machine bad(counts: @mutable OutputCounts, cap: u64) -> u64
    requires counts.written_count <= cap
{ counts.written_count }
""",
            2,
            b"requires counts.written_count <= cap",
        ),
        neg_case(
            "local-subrange-index-non-strict-refused",
            b"""machine main() -> u8 { 42u8 }
machine bad(arr: @[u8], end: u64, rest: u64) -> u8
    requires end <= arr.length
{
    let kinds: @[u8] = @arr[0u64..end];
    match rest <= end && kinds[rest] == 7u8 {
        true -> 1u8,
        false -> 0u8
    }
}
""",
            2,
            b"kinds[rest]",
        ),
        neg_case(
            "local-subrange-index-nonzero-start-refused",
            b"""machine main() -> u8 { 42u8 }
machine bad(arr: @[u8], end: u64, rest: u64) -> u8
    requires 1u64 <= end && end <= arr.length
{
    let kinds: @[u8] = @arr[1u64..end];
    match rest < end && kinds[rest] == 7u8 {
        true -> 1u8,
        false -> 0u8
    }
}
""",
            2,
            b"kinds[rest]",
        ),
        neg_case(
            "local-subrange-index-mutated-end-refused",
            b"""machine main() -> u8 { 42u8 }
machine bad(arr: @[u8], rest: u64) -> u8
    requires 4u64 <= arr.length
{
    mutable end: u64 = 2u64;
    match end <= arr.length {
        true -> {
            let kinds: @[u8] = @arr[0u64..end];
            end = 4u64;
            match rest < end && kinds[rest] == 7u8 {
                true -> 1u8,
                false -> 0u8
            }
        },
        false -> 0u8
    }
}
""",
            2,
            b"kinds[rest]",
        ),
        neg_case(
            "result-slice-eq-wrong-arm-refused",
            b"""machine main() -> u8 { 42u8 }
machine bad(arr: @[u32], flag: bool) -> u64
    ensures result == arr.length
{
    match flag {
        true -> arr.length,
        false -> 0u64
    }
}
""",
            2,
            b"ensures result == arr.length",
        ),
        neg_case(
            "result-slice-eq-only-le-refused",
            b"""machine main() -> u8 { 42u8 }
machine bad(arr: @[u32], n: u64) -> u64
    requires n <= arr.length
    ensures result == arr.length
{
    n
}
""",
            2,
            b"ensures result == arr.length",
        ),
        neg_case(
            "result-param-eq-wrong-param-refused",
            b"""machine main() -> u8 { 42u8 }
machine bad(a: u64, b: u64) -> u64
    requires a <= b
    ensures result == b
{
    a
}
""",
            2,
            b"ensures result == b",
        ),
    ]

    return (
        [
            ("field-scalar-entry-local-subrange-index-and-result-slice-eq",
             application_packet(pos_src.decode()), 42),
        ],
        neg_cases,
    )


def record_match_call_slice_bounds_stmt_modus_ponens_and_slice_rank_cases():
    from compiler_cases import application_packet

    pos_src = rb"""data OutputCounts [copy] {
    written_count: u64;
    required_count: u64;
}

machine include_row(counts: OutputCounts, capacity: u64) -> OutputCounts
    requires counts.written_count <= capacity
    ensures result.written_count <= capacity
{
    let written: u64 = match counts.written_count < capacity {
        true -> counts.written_count + 1u64,
        false -> counts.written_count
    };
    let req: u64 = match counts.required_count < 1000u64 {
        true -> counts.required_count + 1u64,
        false -> counts.required_count
    };
    OutputCounts {
        written_count: written,
        required_count: req
    }
}

machine collect_loop(
    defs: @[u64],
    idx: u64,
    out: @mutable [u64],
    counts: OutputCounts
) -> OutputCounts
    requires idx <= defs.length && counts.written_count <= out.length
    ensures result.written_count <= out.length
    terminates by defs.length - idx
{
    transition idx < defs.length {
        false -> counts,
        true -> {
            let v: u64 = defs[idx];
            let next_written: OutputCounts = match v > 1u64 {
                false -> counts,
                true -> {
                    match counts.written_count < out.length {
                        true -> {
                            out[counts.written_count] = v;
                        },
                        false -> {}
                    };
                    include_row(counts, out.length)
                }
            };
            collect_loop(defs, idx + 1u64, out, next_written)
        }
    }
}

machine collect_entry(defs: @[u64], out: @mutable [u64]) -> OutputCounts
    ensures result.written_count <= out.length
{
    collect_loop(defs, 0u64, out, OutputCounts { .. })
}

machine collect_zero(defs: @[u64], out: @mutable [u64]) -> OutputCounts
    ensures result.written_count <= out.length
{
    collect_loop(defs, 0u64, out, zero_value::<OutputCounts>())
}

machine visit_step(
    executes: bool,
    out_src: @mutable [u64],
    src_cap: u64,
    src_len: u64,
    out_exec: @mutable [u64],
    exec_cap: u64,
    exec_len: u64,
    val: u64
) -> u64
    requires src_cap <= out_src.length && src_len <= src_cap
        && exec_cap <= out_exec.length && exec_len <= exec_cap
{
    match src_len >= src_cap || (executes && exec_len >= exec_cap) {
        true -> 0u64,
        false -> {
            out_src[src_len] = val;
            let next_exec: u64 = match executes {
                true -> {
                    out_exec[exec_len] = val;
                    exec_len + 1u64
                },
                false -> exec_len
            };
            next_exec
        }
    }
}

machine shrink_prefix(slots: @[u64], acc: u64) -> u64
    terminates by slots.length
{
    match slots.length == 0u64 {
        true -> acc,
        false -> {
            let last: u64 = slots[slots.length - 1u64];
            let next_acc: u64 = match last < 100u64 && acc < 100u64 {
                true -> acc + last,
                false -> acc
            };
            shrink_prefix(@slots[0u64..slots.length - 1u64], next_acc)
        }
    }
}

machine shrink_tail(slots: @[u64], acc: u64) -> u64
    terminates by slots.length
{
    match slots.length == 0u64 {
        true -> acc,
        false -> {
            let head: u64 = slots[0u64];
            let next_acc: u64 = match head < 100u64 && acc < 100u64 {
                true -> acc + head,
                false -> acc
            };
            shrink_tail(@slots[1u64..slots.length], next_acc)
        }
    }
}

machine main() -> u8 {
    let defs: [u64; 4] = [1u64, 5u64, 0u64, 9u64];
    mutable out_a: [u64; 2] = [0u64, 0u64];
    mutable out_b: [u64; 1] = [0u64];
    let c_a: OutputCounts = collect_entry(@defs[0u64..4u64], @mutable out_a[0u64..2u64]);
    let c_b: OutputCounts = collect_zero(@defs[0u64..4u64], @mutable out_b[0u64..1u64]);
    mutable src_buf: [u64; 2] = [0u64, 0u64];
    mutable exec_buf: [u64; 2] = [0u64, 0u64];
    let e1: u64 = visit_step(true, @mutable src_buf[0u64..2u64], 2u64, 0u64, @mutable exec_buf[0u64..2u64], 2u64, 0u64, 11u64);
    let e2: u64 = visit_step(false, @mutable src_buf[0u64..2u64], 2u64, 1u64, @mutable exec_buf[0u64..2u64], 2u64, 2u64, 13u64);
    let nums: [u64; 3] = [3u64, 4u64, 5u64];
    let p_sum: u64 = shrink_prefix(@nums[0u64..3u64], 0u64);
    let t_sum: u64 = shrink_tail(@nums[0u64..3u64], 0u64);
    match c_a.written_count == 2u64 && c_b.written_count == 1u64
        && e1 == 1u64 && e2 == 2u64 && exec_buf[0u64] == 11u64
        && p_sum == 12u64 && t_sum == 12u64 {
        true -> 42u8,
        false -> 1u8
    }
}
"""

    def neg_case(name, src, code, marker):
        pkt = application_packet(src.decode())
        arena_len = int.from_bytes(pkt[32:36], "little")
        arena = pkt[len(pkt) - arena_len:]
        off = arena.index(marker)
        return (name, pkt, (code, off))

    neg_cases = [
        neg_case(
            "record-match-call-slice-wrong-arm-refused",
            b"""machine main() -> u8 { 42u8 }
data OutputCounts [copy] { written_count: u64; }
machine take(out: @mutable [u64], counts: OutputCounts) -> u64
    requires counts.written_count <= out.length
{ counts.written_count }
machine bad(out: @mutable [u64], counts: OutputCounts, flag: bool) -> u64
    requires counts.written_count <= out.length
{
    let next: OutputCounts = match flag {
        false -> counts,
        true -> {
            let x: u64 = 99u64;
            OutputCounts { written_count: x }
        }
    };
    take(out, next)
}
""",
            2,
            b"take(out, next)",
        ),
        neg_case(
            "record-match-call-slice-wrong-slice-refused",
            b"""machine main() -> u8 { 42u8 }
data OutputCounts [copy] { written_count: u64; }
machine include_row(counts: OutputCounts, cap: u64) -> OutputCounts
    requires counts.written_count <= cap
    ensures result.written_count <= cap
{ counts }
machine take(out: @mutable [u64], counts: OutputCounts) -> u64
    requires counts.written_count <= out.length
{ counts.written_count }
machine bad(out: @mutable [u64], other: @[u64], counts: OutputCounts, flag: bool) -> u64
    requires counts.written_count <= out.length && counts.written_count <= other.length
{
    let next: OutputCounts = match flag {
        false -> counts,
        true -> {
            let _: u64 = 0u64;
            include_row(counts, other.length)
        }
    };
    take(out, next)
}
""",
            2,
            b"take(out, next)",
        ),
        neg_case(
            "record-match-call-slice-strict-zero-refused",
            b"""machine main() -> u8 { 42u8 }
data OutputCounts [copy] { written_count: u64; }
machine take_strict(out: @mutable [u64], counts: OutputCounts) -> u64
    requires counts.written_count < out.length
{ counts.written_count }
machine bad(out: @mutable [u64]) -> u64 {
    take_strict(out, OutputCounts { .. })
}
""",
            2,
            b"take_strict(out, OutputCounts { .. })",
        ),
        neg_case(
            "stmt-modus-ponens-false-arm-refused",
            b"""machine main() -> u8 { 42u8 }
machine bad(executes: bool, out_exec: @mutable [u64], exec_cap: u64, exec_len: u64) -> u64
    requires exec_cap <= out_exec.length && exec_len <= exec_cap
{
    match executes && exec_len >= exec_cap {
        true -> 0u64,
        false -> {
            let _: u64 = match executes {
                true -> 0u64,
                false -> {
                    out_exec[exec_len] = 1u64;
                    1u64
                }
            };
            0u64
        }
    }
}
""",
            2,
            b"out_exec[exec_len]",
        ),
        neg_case(
            "stmt-modus-ponens-wrong-flag-refused",
            b"""machine main() -> u8 { 42u8 }
machine bad(executes: bool, other: bool, out_exec: @mutable [u64], exec_cap: u64, exec_len: u64) -> u64
    requires exec_cap <= out_exec.length && exec_len <= exec_cap
{
    match executes && exec_len >= exec_cap {
        true -> 0u64,
        false -> {
            let _: u64 = match other {
                true -> {
                    out_exec[exec_len] = 1u64;
                    1u64
                },
                false -> 0u64
            };
            0u64
        }
    }
}
""",
            2,
            b"out_exec[exec_len]",
        ),
        neg_case(
            "stmt-modus-ponens-mutated-flag-refused",
            b"""machine main() -> u8 { 42u8 }
machine bad(out_exec: @mutable [u64], exec_cap: u64, exec_len: u64) -> u64
    requires exec_cap <= out_exec.length && exec_len <= exec_cap
{
    mutable flag: bool = false;
    match flag && exec_len >= exec_cap {
        true -> 0u64,
        false -> {
            flag = true;
            let _: u64 = match flag {
                true -> {
                    out_exec[exec_len] = 1u64;
                    1u64
                },
                false -> 0u64
            };
            0u64
        }
    }
}
""",
            2,
            b"out_exec[exec_len]",
        ),
        neg_case(
            "slice-len-rank-unchanged-refused",
            b"""machine main() -> u8 { 42u8 }
machine bad(slots: @[u64]) -> u64
    terminates by slots.length
{
    match slots.length == 0u64 {
        true -> 0u64,
        false -> bad(slots)
    }
}
""",
            2,
            b"bad(slots)",
        ),
        neg_case(
            "slice-len-rank-full-subrange-refused",
            b"""machine main() -> u8 { 42u8 }
machine bad(slots: @[u64]) -> u64
    terminates by slots.length
{
    match slots.length == 0u64 {
        true -> 0u64,
        false -> bad(@slots[0u64..slots.length])
    }
}
""",
            2,
            b"bad(@slots[0u64..slots.length])",
        ),
        neg_case(
            "slice-len-rank-unrelated-slice-refused",
            b"""machine main() -> u8 { 42u8 }
machine bad(slots: @[u64], other: @[u64]) -> u64
    terminates by slots.length
{
    match slots.length == 0u64 {
        true -> 0u64,
        false -> bad(other, slots)
    }
}
""",
            2,
            b"bad(other, slots)",
        ),
    ]

    return (
        [
            ("record-match-call-slice-bounds-stmt-modus-ponens-and-slice-rank",
             application_packet(pos_src.decode()), 42),
        ],
        neg_cases,
    )


def mut_slice_guard_order_bsearch_diff_and_call_slice_ceiling_cases():
    from compiler_cases import application_packet

    pos_src = rb"""
data Step [copy] {
    permits: u64;
}

machine acquire_capacity(available: @mutable [u64], target: u64, step: Step) -> bool {
    match target < available.length && available[target] >= step.permits {
        true -> {
            available[target] = available[target] - step.permits;
            true
        },
        false -> false
    }
}

machine remaining_below_cap(available: @mutable [u64], target: u64, cap: u64) -> u64 {
    match target < available.length && available[target] <= cap {
        true -> {
            let rem: u64 = cap - available[target];
            rem
        },
        false -> 0u64
    }
}

machine bsearch_loop(rows: @[u64], len: u64, key: u64, lo: u64, span: u64) -> u64
    requires len <= rows.length && lo <= len && span <= len - lo
    terminates by span
{
    match span == 0u64 {
        true -> lo,
        false -> {
            let span_m1: u64 = span - 1u64;
            let half: u64 = span / 2u64;
            match half <= span_m1 && half < len - lo {
                false -> lo,
                true -> {
                    let mid: u64 = lo + half;
                    let cur: u64 = rows[mid];
                    match cur == key {
                        true -> mid,
                        false ->
                            match cur < key {
                                true -> bsearch_loop(rows, len, key, mid + 1u64, span_m1 - half),
                                false -> bsearch_loop(rows, len, key, lo, half)
                            }
                    }
                }
            }
        }
    }
}

machine copy_start_loop(start: @[u64], idx: u64, pending: @mutable [u64]) -> u64
    requires idx <= start.length && start.length <= pending.length
    ensures result == start.length
    terminates by start.length - idx
{
    match idx == start.length {
        true -> idx,
        false -> {
            pending[idx] = start[idx];
            copy_start_loop(start, idx + 1u64, pending)
        }
    }
}

machine need_pending(pending: @mutable [u64], pending_len: u64) -> u64
    requires pending.length <= 128u64 && pending_len <= pending.length && pending_len <= 128u64
{
    match pending_len > 0u64 {
        true -> pending[pending_len - 1u64],
        false -> 0u64
    }
}

machine run_reach(start: @[u64]) -> u64 {
    match start.length > 128u64 {
        true -> 0u64,
        false -> {
            mutable pending: [u64; 128] = zero_value::<[u64; 128]>();
            let init_pending: u64 = copy_start_loop(start, 0u64, @mutable pending[..]);
            need_pending(@mutable pending[..], init_pending)
        }
    }
}

machine main() -> u8 {
    mutable avail: [u64; 3] = [10u64, 25u64, 5u64];
    let ok1: bool = acquire_capacity(@mutable avail[..], 1u64, Step { permits: 7u64 });
    let rem1: u64 = remaining_below_cap(@mutable avail[..], 1u64, 30u64);
    let sorted: [u64; 5] = [10u64, 20u64, 30u64, 40u64, 50u64];
    let found_idx: u64 = bsearch_loop(@sorted[0u64..5u64], 5u64, 40u64, 0u64, 5u64);
    let last_val: u64 = run_reach(@sorted[0u64..5u64]);
    match ok1 && avail[1u64] == 18u64 && rem1 == 12u64 && found_idx == 3u64 && last_val == 50u64 {
        true -> 42u8,
        false -> 1u8
    }
}
"""

    def neg_case(name, src, status, needle):
        pkt = application_packet(src.decode())
        return (name, pkt, (status, 7 + src.index(needle)))

    neg_cases = [
        neg_case(
            "mut-slice-guard-clobbered-refused",
            b"""machine main() -> u8 { 42u8 }
data Step [copy] { permits: u64; }
machine bad(available: @mutable [u64], target: u64, step: Step) -> bool {
    match target < available.length && available[target] >= step.permits {
        true -> {
            available[0u64] = 0u64;
            available[target] = available[target] - step.permits;
            true
        },
        false -> false
    }
}
""",
            2,
            b"- step.permits",
        ),
        neg_case(
            "mut-slice-guard-mutated-index-refused",
            b"""machine main() -> u8 { 42u8 }
data Step [copy] { permits: u64; }
machine bad(available: @mutable [u64], init_target: u64, step: Step) -> bool {
    mutable target: u64 = init_target;
    match target < available.length && available[target] >= step.permits {
        true -> {
            target = 0u64;
            match target < available.length {
                true -> {
                    available[target] = available[target] - step.permits;
                    true
                },
                false -> false
            }
        },
        false -> false
    }
}
""",
            2,
            b"- step.permits",
        ),
        neg_case(
            "mut-slice-guard-strict-from-incl-refused",
            b"""machine main() -> u8 { 42u8 }
data Step [copy] { permits: u64; }
machine need_lt(a: u64, b: u64) -> u64 requires a < b { b - a }
machine bad(available: @mutable [u64], target: u64, step: Step) -> u64 {
    match target < available.length && available[target] >= step.permits {
        true -> need_lt(step.permits, available[target]),
        false -> 0u64
    }
}
""",
            2,
            b"need_lt(step.permits, available[target])",
        ),
        neg_case(
            "bsearch-diff-extra-add-refused",
            b"""machine main() -> u8 { 42u8 }
machine bad(rows: @[u64], len: u64, lo: u64, span: u64) -> u64
    requires len <= rows.length && lo <= len && span <= len - lo
    terminates by span
{
    match span == 0u64 {
        true -> lo,
        false -> {
            let span_m1: u64 = span - 1u64;
            let half: u64 = span / 2u64;
            match half <= span_m1 && half < len - lo {
                false -> lo,
                true -> {
                    let mid: u64 = lo + half;
                    match mid + 1u64 < len {
                        true -> bad(rows, len, mid + 2u64, span_m1 - half),
                        false -> lo
                    }
                }
            }
        }
    }
}
""",
            2,
            b"bad(rows, len, mid + 2u64, span_m1 - half)",
        ),
        neg_case(
            "bsearch-diff-unmatched-sub-refused",
            b"""machine main() -> u8 { 42u8 }
machine bad(rows: @[u64], len: u64, lo: u64, span: u64) -> u64
    requires len <= rows.length && lo <= len && span <= len - lo
    terminates by span
{
    match span == 0u64 {
        true -> lo,
        false -> {
            let half: u64 = span / 2u64;
            match half < span && half < len - lo {
                false -> lo,
                true -> {
                    let mid: u64 = lo + half;
                    bad(rows, len, mid + 1u64, span - half)
                }
            }
        }
    }
}
""",
            2,
            b"bad(rows, len, mid + 1u64, span - half)",
        ),
        neg_case(
            "bsearch-diff-wrong-minuend-refused",
            b"""machine main() -> u8 { 42u8 }
machine bad(rows: @[u64], len: u64, lo: u64, span: u64, other: u64) -> u64
    requires len <= rows.length && lo <= len && span <= len - lo && other > 0u64
    terminates by span
{
    match span == 0u64 {
        true -> lo,
        false -> {
            let other_m1: u64 = other - 1u64;
            let half: u64 = span / 2u64;
            match half <= other_m1 && half < span && half < len - lo && other_m1 - half < span {
                false -> lo,
                true -> {
                    let mid: u64 = lo + half;
                    bad(rows, len, mid + 1u64, other_m1 - half, other)
                }
            }
        }
    }
}
""",
            2,
            b"bad(rows, len, mid + 1u64, other_m1 - half, other)",
        ),
        neg_case(
            "call-slice-ceiling-unguarded-refused",
            b"""machine main() -> u8 { 42u8 }
machine copy_len(start: @[u64]) -> u64 ensures result == start.length { start.length }
machine need_le_128(n: u64) -> u64 requires n <= 128u64 { n }
machine bad(start: @[u64]) -> u64 {
    let n: u64 = copy_len(start);
    need_le_128(n)
}
""",
            2,
            b"need_le_128(n)",
        ),
        neg_case(
            "call-slice-ceiling-too-tight-refused",
            b"""machine main() -> u8 { 42u8 }
machine copy_len(start: @[u64]) -> u64 ensures result == start.length { start.length }
machine need_le_128(n: u64) -> u64 requires n <= 128u64 { n }
machine bad(start: @[u64]) -> u64 {
    match start.length <= 129u64 {
        true -> {
            let n: u64 = copy_len(start);
            need_le_128(n)
        },
        false -> 0u64
    }
}
""",
            2,
            b"need_le_128(n)",
        ),
        neg_case(
            "call-slice-ceiling-wrong-slice-refused",
            b"""machine main() -> u8 { 42u8 }
machine copy_other(start: @[u64], other: @[u64]) -> u64 ensures result <= other.length { other.length }
machine need_le_128(n: u64) -> u64 requires n <= 128u64 { n }
machine bad(start: @[u64], other: @[u64]) -> u64 {
    match start.length <= 128u64 {
        true -> {
            let n: u64 = copy_other(start, other);
            need_le_128(n)
        },
        false -> 0u64
    }
}
""",
            2,
            b"need_le_128(n)",
        ),
    ]

    return (
        [
            ("mut-slice-guard-order-bsearch-diff-and-call-slice-ceiling",
             application_packet(pos_src.decode()), 42),
        ],
        neg_cases,
    )


def subrange_self_len_zero_field_and_guarded_weighted_rank_cases():
    from compiler_cases import application_packet

    pos_src = rb"""
data Proto [copy] {
    step_len: u64;
}

data Bag [copy] {
    items: [u64; 4];
    count: u64;
}

machine write_first(out: @mutable [u64], v: u64) -> u64
    ensures result <= out.length
{
    match out.length > 0u64 {
        true -> {
            out[0u64] = v;
            1u64
        },
        false -> 0u64
    }
}

machine append_tail(buf: @mutable [u64], off: u64, v: u64) -> u64
    requires off <= buf.length
    ensures result <= buf.length
{
    let wrote: u64 = write_first(@mutable buf[off..buf.length], v);
    match wrote <= buf.length - off {
        true -> off + wrote,
        false -> off
    }
}

machine sum_slice(s: @mutable [u64], idx: u64, acc: u64) -> u64
    requires idx <= s.length && acc <= 1000u64
    terminates by s.length - idx
{
    match idx == s.length {
        true -> acc,
        false -> {
            let v: u64 = s[idx];
            match v <= 100u64 && acc <= 900u64 {
                true -> sum_slice(s, idx + 1u64, acc + v),
                false -> acc
            }
        }
    }
}

machine count_steps(proto: Proto, pos: u64, acc: u64) -> u64
    requires pos <= proto.step_len && acc <= 1000u64
    terminates by proto.step_len - pos
{
    match pos < proto.step_len {
        false -> acc,
        true -> match acc < 1000u64 {
            true -> count_steps(proto, pos + 1u64, acc + 1u64),
            false -> acc
        }
    }
}

machine run_proto_slice(parts: @[Proto], idx: u64) -> u64
    requires idx < parts.length
{
    let c1: u64 = count_steps(parts[idx], 0u64, 0u64);
    let c2: u64 = count_steps(Proto { step_len: 5u64 }, 3u64, 0u64);
    match c1 <= 1000u64 && c2 <= 1000u64 {
        true -> c1 + c2,
        false -> 0u64
    }
}

machine dfs_weighted(sp: u64, rem: u64, acc: u64) -> u64
    requires sp <= 1048576u64 && rem <= 1048576u64 && acc <= 1000u64
    terminates by 2u64 * rem + sp
{
    transition sp == 0u64 {
        true -> acc,
        false -> {
            let next_sp_base: u64 = sp - 1u64;
            let added: u64 = match rem >= 2u64 { true -> 2u64, false -> 0u64 };
            let next_sp: u64 = match added <= 1048576u64 - next_sp_base {
                true -> next_sp_base + added,
                false -> next_sp_base
            };
            let next_rem: u64 = match added <= rem { true -> rem - added, false -> rem };
            transition 2u64 * next_rem + next_sp < 2u64 * rem + sp && acc < 1000u64 {
                true -> dfs_weighted(next_sp, next_rem, acc + 1u64),
                false -> acc
            }
        }
    }
}

machine main() -> u8 {
    mutable buf: [u64; 4] = [1u64, 2u64, 0u64, 0u64];
    let n1: u64 = append_tail(@mutable buf[..], 2u64, 9u64);
    mutable bag: Bag = Bag { items: [3u64, 4u64, 5u64, 0u64], count: 3u64 };
    let bag_sum: u64 = match bag.count <= 4u64 {
        true -> sum_slice(@mutable bag.items[0u64..bag.count], 0u64, 0u64),
        false -> 0u64
    };
    let ps: [Proto; 2] = [Proto { step_len: 4u64 }, Proto { step_len: 6u64 }];
    let steps_total: u64 = run_proto_slice(@ps[0u64..2u64], 1u64);
    let dfs_n: u64 = dfs_weighted(1u64, 4u64, 0u64);
    match n1 == 3u64 && buf[2u64] == 9u64 && bag_sum == 12u64 && steps_total == 8u64 && dfs_n == 5u64 {
        true -> 42u8,
        false -> 1u8
    }
}
"""

    def neg_case(name, src, status, needle):
        pkt = application_packet(src.decode())
        return (name, pkt, (status, 7 + src.index(needle)))

    neg_cases = [
        neg_case(
            "subrange-self-len-double-mut-borrow-refused",
            b"""machine main() -> u8 { 42u8 }
machine two(a: @mutable [u64], b: @mutable [u64]) -> u64 { a.length }
machine bad(buf: @mutable [u64]) -> u64 {
    two(@mutable buf[..], @mutable buf[0u64..buf.length])
}
""",
            1,
            b"machine bad(",
        ),
        neg_case(
            "subrange-self-len-start-past-end-refused",
            b"""machine main() -> u8 { 42u8 }
machine take(a: @mutable [u64]) -> u64 { a.length }
machine bad(buf: @mutable [u64], off: u64) -> u64 {
    take(@mutable buf[off..buf.length])
}
""",
            2,
            b"..buf.length",
        ),
        neg_case(
            "subrange-self-len-impure-end-refused",
            b"""machine main() -> u8 { 42u8 }
machine take(a: @mutable [u64]) -> u64 { a.length }
machine get_len(a: @[u64]) -> u64 ensures result <= a.length { a.length }
machine bad(buf: @mutable [u64]) -> u64 {
    take(@mutable buf[0u64..get_len(@buf[..])])
}
""",
            2,
            b"..get_len",
        ),
        neg_case(
            "field-zero-strict-refused",
            b"""machine main() -> u8 { 42u8 }
data Proto [copy] { step_len: u64; }
machine need_lt(p: Proto, pos: u64) -> u64 requires pos < p.step_len { pos }
machine bad(parts: @[Proto], i: u64) -> u64 requires i < parts.length {
    need_lt(parts[i], 0u64)
}
""",
            2,
            b"need_lt(parts[i], 0u64)",
        ),
        neg_case(
            "field-nonzero-slice-read-refused",
            b"""machine main() -> u8 { 42u8 }
data Proto [copy] { step_len: u64; }
machine need_le(p: Proto, pos: u64) -> u64 requires pos <= p.step_len { pos }
machine bad(parts: @[Proto], i: u64) -> u64 requires i < parts.length {
    need_le(parts[i], 1u64)
}
""",
            2,
            b"need_le(parts[i], 1u64)",
        ),
        neg_case(
            "field-struct-literal-exceeds-refused",
            b"""machine main() -> u8 { 42u8 }
data Proto [copy] { step_len: u64; }
machine need_le(p: Proto, pos: u64) -> u64 requires pos <= p.step_len { pos }
machine bad() -> u64 {
    need_le(Proto { step_len: 2u64 }, 3u64)
}
""",
            2,
            b"need_le(Proto { step_len: 2u64 }, 3u64)",
        ),
        neg_case(
            "weighted-pair-guard-nonstrict-refused",
            b"""machine main() -> u8 { 42u8 }
machine bad(sp: u64, rem: u64) -> u64
    requires sp <= 1048576u64 && rem <= 1048576u64
    terminates by 2u64 * rem + sp
{
    transition sp == 0u64 {
        true -> 0u64,
        false -> {
            transition 2u64 * rem + sp <= 2u64 * rem + sp {
                true -> bad(sp, rem),
                false -> 0u64
            }
        }
    }
}
""",
            2,
            b"bad(sp, rem)",
        ),
        neg_case(
            "weighted-pair-guard-wrong-weight-refused",
            b"""machine main() -> u8 { 42u8 }
machine bad(sp: u64, rem: u64) -> u64
    requires sp <= 1048576u64 && rem <= 1048576u64
    terminates by 2u64 * rem + sp
{
    transition rem == 0u64 {
        true -> 0u64,
        false -> {
            let next_rem: u64 = rem - 1u64;
            let next_sp: u64 = match sp <= 1048574u64 { true -> sp + 2u64, false -> sp };
            transition 3u64 * next_rem + next_sp < 3u64 * rem + sp {
                true -> bad(next_sp, next_rem),
                false -> 0u64
            }
        }
    }
}
""",
            2,
            b"bad(next_sp, next_rem)",
        ),
        neg_case(
            "weighted-pair-unbounded-entry-refused",
            b"""machine main() -> u8 { 42u8 }
machine bad(sp: u64, rem: u64) -> u64
    terminates by 2u64 * rem + sp
{
    transition sp == 0u64 {
        true -> 0u64,
        false -> bad(sp - 1u64, rem)
    }
}
""",
            1,
            b"machine bad(",
        ),
    ]

    return (
        [
            ("subrange-self-len-zero-field-and-guarded-weighted-rank",
             application_packet(pos_src.decode()), 42),
        ],
        neg_cases,
    )


def cast_sum_mut_rec_rank_and_assigned_bound_cases():
    from compiler_cases import application_packet

    def neg_case(name, src_bytes, expected_status, needle):
        pkt = application_packet(src_bytes.decode())
        return (name, pkt, (expected_status, 7 + src_bytes.index(needle)))

    pos_src = rb"""
data Table {
    entries: [u64; 8];
    slots: [u16; 8];
    entry_count: u64;
    promoted: bool;
}

machine shift_right_strict(v: u64, amt: u64) -> u64
    requires amt < 64u64
{
    v >> amt
}

machine extract_field(input: u64, shift: u8, width: u8) -> u64
    requires width >= 1u8 && width <= 63u8 && shift <= 63u8 && (shift as u64) + (width as u64) <= 64u64
{
    let shift_u64: u64 = shift as u64;
    let width_u64: u64 = width as u64;
    let period_shift: u64 = shift_u64 + width_u64;
    match period_shift == 64u64 {
        true -> input >> shift_u64,
        _ -> shift_right_strict(input, period_shift)
    }
}

machine low_bits(input: u64, width: u8) -> u64 {
    match width >= 1u8 && width <= 63u8 {
        true -> extract_field(input, 0u8, width),
        _ -> 0u64
    }
}

machine mid_bits(input: u64, shift: u8, width: u8) -> u64 {
    match shift <= 63u8 && width >= 1u8 && width <= 63u8 && (shift as u64) + (width as u64) <= 64u64 {
        true -> extract_field(input, shift, width),
        _ -> 0u64
    }
}

machine hash_entry(v: u64) -> u64 {
    (v ^ 3u64) & 7u64
}

machine place_slot(slots: @mutable [u16], entry_index: u64, slot_pos: u64)
    requires entry_index < 8u64 && slot_pos < slots.length
{
    slots[slot_pos] = (entry_index + 1u64) as u16;
}

machine promote_loop(table: @mutable Table, entry_index: u64)
    requires entry_index <= table.entry_count && table.entry_count <= 8u64
    terminates by table.entry_count - entry_index
{
    transition entry_index == table.entry_count {
        true -> {},
        false -> {
            let start_slot: u64 = hash_entry(table.entries[entry_index]) & 7u64;
            place_slot(@mutable table.slots[..], entry_index, start_slot);
            promote_loop(table, entry_index + 1u64)
        }
    }
}

machine push_and_promote(table: @mutable Table, val: u64) -> bool {
    match table.entry_count < 8u64 {
        false -> false,
        true -> {
            let entry_index: u64 = table.entry_count;
            table.entries[entry_index] = val;
            table.entry_count = entry_index + 1u64;
            match table.entry_count > 1u64 {
                true -> {
                    table.promoted = true;
                    promote_loop(table, 0u64);
                },
                false -> {}
            };
            true
        }
    }
}

machine main() -> u8 {
    let a: u64 = low_bits(128u64, 4u8);
    let b: u64 = mid_bits(256u64, 4u8, 4u8);
    let c: u64 = mid_bits(256u64, 8u8, 56u8);
    mutable t: Table;
    let p1: bool = push_and_promote(@mutable t, 5u64);
    let p2: bool = push_and_promote(@mutable t, 6u64);
    match a == 8u64 && b == 1u64 && c == 1u64 && p1 && p2 && t.promoted && t.entry_count == 2u64 && t.slots[6u64] == 1u16 && t.slots[5u64] == 2u16 {
        true -> 42u8,
        _ -> 1u8
    }
}
"""

    neg_cases = [
        neg_case(
            "cast-sum-u64-ceiling-exceeded-refused",
            b"""machine main() -> u8 { 42u8 }
machine need(shift: u8, width: u8) -> u64
    requires width >= 1u8 && width <= 63u8 && shift <= 63u8 && (shift as u64) + (width as u64) <= 64u64
{
    (shift as u64) + (width as u64)
}
machine bad(shift: u8, width: u8) -> u64 {
    match shift <= 63u8 && width >= 1u8 && width <= 63u8 && (shift as u64) + (width as u64) <= 65u64 {
        true -> need(shift, width),
        _ -> 0u64
    }
}
""",
            2,
            b"need(shift, width)",
        ),
        neg_case(
            "cast-sum-bounded-sum-exceeds-refused",
            b"""machine main() -> u8 { 42u8 }
machine need(shift: u8, width: u8) -> u64
    requires (shift as u64) + (width as u64) <= 64u64
{
    (shift as u64) + (width as u64)
}
machine bad(width: u8) -> u64 {
    match width <= 65u8 {
        true -> need(0u8, width),
        _ -> 0u64
    }
}
""",
            2,
            b"need(0u8, width)",
        ),
        neg_case(
            "cast-sum-signed-widening-refused",
            b"""machine main() -> u8 { 42u8 }
machine bad(shift: i8, width: u8) -> u64
    requires (shift as u64) + (width as u64) <= 64u64
{
    0u64
}
""",
            2,
            b"<= 64u64",
        ),
        neg_case(
            "mut-rec-rank-mutated-limit-call-refused",
            b"""machine main() -> u8 { 42u8 }
data Table {
    slots: [u16; 8];
    entry_count: u64;
}
machine bump_count(table: @mutable Table) {
    table.entry_count = 8u64;
}
machine bad(table: @mutable Table, entry_index: u64)
    requires entry_index <= table.entry_count && table.entry_count <= 8u64
    terminates by table.entry_count - entry_index
{
    transition entry_index == table.entry_count {
        true -> {},
        false -> {
            bump_count(table);
            bad(table, entry_index + 1u64)
        }
    }
}
""",
            2,
            b"bad(table, entry_index + 1u64)",
        ),
        neg_case(
            "mut-rec-rank-mutated-limit-store-refused",
            b"""machine main() -> u8 { 42u8 }
data Table {
    slots: [u16; 8];
    entry_count: u64;
}
machine bad(table: @mutable Table, entry_index: u64)
    requires entry_index <= table.entry_count && table.entry_count <= 8u64
    terminates by table.entry_count - entry_index
{
    transition entry_index == table.entry_count {
        true -> {},
        false -> {
            table.entry_count = 8u64;
            bad(table, entry_index + 1u64)
        }
    }
}
""",
            2,
            b"bad(table, entry_index + 1u64)",
        ),
        neg_case(
            "mut-rec-rank-unguarded-eq-refused",
            b"""machine main() -> u8 { 42u8 }
data Table {
    slots: [u16; 8];
    entry_count: u64;
}
machine bad(table: @mutable Table, entry_index: u64)
    requires entry_index <= table.entry_count && table.entry_count <= 8u64
    terminates by table.entry_count - entry_index
{
    bad(table, entry_index + 1u64)
}
""",
            2,
            b"bad(table, entry_index + 1u64)",
        ),
        neg_case(
            "assigned-bound-overshoot-refused",
            b"""machine main() -> u8 { 42u8 }
data Table {
    entry_count: u64;
}
machine need_le8(table: @mutable Table)
    requires table.entry_count <= 8u64
{
}
machine bad(table: @mutable Table) {
    match table.entry_count < 8u64 {
        true -> {
            let idx: u64 = table.entry_count;
            table.entry_count = idx + 2u64;
            need_le8(table);
        },
        false -> {}
    };
}
""",
            2,
            b"need_le8(table)",
        ),
        neg_case(
            "assigned-bound-call-clobber-refused",
            b"""machine main() -> u8 { 42u8 }
data Table {
    entry_count: u64;
}
machine clobber(table: @mutable Table) {
    table.entry_count = 99u64;
}
machine need_le8(table: @mutable Table)
    requires table.entry_count <= 8u64
{
}
machine bad(table: @mutable Table) {
    table.entry_count = 3u64;
    clobber(table);
    need_le8(table);
}
""",
            2,
            b"need_le8(table)",
        ),
        neg_case(
            "assigned-bound-sibling-arm-refused",
            b"""machine main() -> u8 { 42u8 }
data Table {
    entry_count: u64;
}
machine need_le8(table: @mutable Table)
    requires table.entry_count <= 8u64
{
}
machine bad(table: @mutable Table, flag: bool) {
    match flag {
        true -> {
            table.entry_count = 3u64;
        },
        false -> {
            need_le8(table);
        }
    };
}
""",
            2,
            b"need_le8(table)",
        ),
    ]

    return (
        [
            ("cast-sum-mut-rec-rank-and-assigned-bound",
             application_packet(pos_src.decode()), 42),
        ],
        neg_cases,
    )


def weighted_pair_field_and_triple_delta_cases():
    from compiler_cases import application_packet

    def neg_case(name, src_bytes, expected_status, needle):
        pkt = application_packet(src_bytes.decode())
        return (name, pkt, (expected_status, 7 + src_bytes.index(needle)))

    pos_src = rb"""
data Stack8 [copy] {
    len: u64;
    top: u64;
}

machine stack_pop(st: Stack8) -> Stack8
    requires st.len >= 1u64 && st.len <= 8u64
    ensures result.len <= 8u64
{
    Stack8 { len: st.len - 1u64, top: st.top }
}

machine stack_push2(st: Stack8, v: u64) -> Stack8
    requires st.len <= 6u64
    ensures result.len <= 8u64
{
    Stack8 { len: st.len + 2u64, top: v }
}

machine dfs_guarded(st: Stack8, rem: u64, acc: u64) -> u64
    requires st.len <= 8u64 && rem <= 16u64 && acc <= 1000u64
    terminates by 9u64 * rem + st.len
{
    transition st.len == 0u64 || acc >= 1000u64 {
        true -> acc,
        false -> {
            let popped: Stack8 = stack_pop(st);
            transition rem > 0u64 && popped.len <= 6u64 {
                true -> {
                    let pushed: Stack8 = stack_push2(popped, st.top);
                    transition pushed.len <= 8u64 && 9u64 * (rem - 1u64) + pushed.len < 9u64 * rem + st.len {
                        true -> dfs_guarded(pushed, rem - 1u64, acc + 1u64),
                        false -> acc
                    }
                },
                false -> {
                    transition popped.len < st.len && 9u64 * rem + popped.len < 9u64 * rem + st.len {
                        true -> dfs_guarded(popped, rem, acc + 1u64),
                        false -> acc
                    }
                }
            }
        }
    }
}

machine dfs_structural(st: Stack8, rem: u64, acc: u64) -> u64
    requires st.len <= 8u64 && rem <= 16u64 && acc <= 1000u64
    terminates by 9u64 * rem + st.len
{
    transition st.len == 0u64 || acc >= 1000u64 {
        true -> acc,
        false -> {
            let popped: Stack8 = stack_pop(st);
            transition rem > 0u64 && popped.len <= 6u64 {
                true -> {
                    let pushed: Stack8 = stack_push2(popped, st.top);
                    dfs_structural(pushed, rem - 1u64, acc + 1u64)
                },
                false -> {
                    transition popped.len < st.len {
                        true -> dfs_structural(popped, rem, acc + 1u64),
                        false -> acc
                    }
                }
            }
        }
    }
}

data StepRes [copy] {
    pushed: bool;
    sp: u64;
}

machine try_push(buf: @mutable [u64], sp: u64, do_push: bool) -> StepRes
    requires sp <= buf.length
    ensures result.sp >= sp && result.sp <= buf.length
{
    transition do_push && sp < buf.length {
        true -> {
            buf[sp] = sp;
            StepRes { pushed: true, sp: sp + 1u64 }
        },
        false -> StepRes { pushed: false, sp: sp }
    }
}

machine topo_walk(buf: @mutable [u64], sp: u64, rem_u: u64, rem_e: u64, acc: u64) -> u64
    requires sp <= buf.length && buf.length <= 1048576u64 && rem_u <= 1048576u64 && rem_e <= 1048576u64 && acc <= 1000u64
    terminates by 2u64 * rem_u + rem_e + sp
{
    transition sp == 0u64 || acc >= 1000u64 {
        true -> acc,
        false -> {
            let top: u64 = sp - 1u64;
            transition rem_e == 0u64 {
                true -> topo_walk(buf, top, rem_u, rem_e, acc + 1u64),
                false -> {
                    let step: StepRes = try_push(buf, sp, rem_u > 0u64);
                    transition step.pushed {
                        true -> {
                            let added: u64 = step.sp - sp;
                            transition added == 1u64 && rem_u > 0u64 {
                                true -> topo_walk(buf, step.sp, rem_u - 1u64, rem_e, acc + 1u64),
                                false -> acc
                            }
                        },
                        false -> topo_walk(buf, sp, rem_u, rem_e - 1u64, acc + 1u64)
                    }
                }
            }
        }
    }
}

machine triple_add_b(a: u64, b: u64, c: u64, acc: u64) -> u64
    requires a <= 100u64 && b <= 100u64 && c <= 100u64 && acc <= 1000u64
    terminates by 2u64 * a + b + c
{
    transition a > 0u64 && b < 100u64 && acc < 1000u64 {
        true -> triple_add_b(a - 1u64, b + 1u64, c, acc + 1u64),
        false -> acc
    }
}

machine main() -> u8 {
    let s0: Stack8 = Stack8 { len: 1u64, top: 7u64 };
    let r1: u64 = dfs_guarded(s0, 2u64, 0u64);
    let r2: u64 = dfs_structural(s0, 2u64, 0u64);
    mutable buf: [u64; 8] = [0u64, 0u64, 0u64, 0u64, 0u64, 0u64, 0u64, 0u64];
    let r3: u64 = topo_walk(@mutable buf[..], 1u64, 2u64, 2u64, 0u64);
    let r4: u64 = triple_add_b(3u64, 1u64, 2u64, 0u64);
    match r1 == 5u64 && r2 == 5u64 && r3 == 7u64 && r4 == 3u64 {
        true -> 42u8,
        _ -> 1u8
    }
}
"""

    neg_cases = [
        neg_case(
            "weighted-pair-field-missing-entry-bound-refused",
            b"""machine main() -> u8 { 42u8 }
data Stack8 [copy] { len: u64; }
machine bad(st: Stack8, rem: u64) -> u64
    requires rem <= 16u64
    terminates by 9u64 * rem + st.len
{
    transition rem == 0u64 {
        true -> 0u64,
        false -> bad(st, rem - 1u64)
    }
}
""",
            1,
            b"machine bad(",
        ),
        neg_case(
            "weighted-pair-field-overshoot-field-refused",
            b"""machine main() -> u8 { 42u8 }
data Stack8 [copy] { len: u64; }
machine bad(st: Stack8, rem: u64) -> u64
    requires st.len <= 8u64 && rem <= 16u64
    terminates by 9u64 * rem + st.len
{
    transition rem == 0u64 {
        true -> 0u64,
        false -> {
            let big: Stack8 = Stack8 { len: 9u64 };
            transition big.len <= 9u64 {
                true -> bad(big, rem - 1u64),
                false -> 0u64
            }
        }
    }
}
""",
            2,
            b"bad(big, rem - 1u64)",
        ),
        neg_case(
            "weighted-pair-field-mutable-local-refused",
            b"""machine main() -> u8 { 42u8 }
data Stack8 [copy] { len: u64; }
machine bad(st: Stack8, rem: u64) -> u64
    requires st.len <= 8u64 && rem <= 16u64
    terminates by 9u64 * rem + st.len
{
    transition st.len == 0u64 {
        true -> 0u64,
        false -> {
            mutable popped: Stack8 = Stack8 { len: st.len - 1u64 };
            transition popped.len < st.len && 9u64 * rem + popped.len < 9u64 * rem + st.len {
                true -> {
                    popped.len = 8u64;
                    bad(popped, rem)
                },
                false -> 0u64
            }
        }
    }
}
""",
            2,
            b"bad(popped, rem)",
        ),
        neg_case(
            "weighted-pair-field-wrong-field-guard-refused",
            b"""machine main() -> u8 { 42u8 }
data Stack8 [copy] { len: u64; other: u64; }
machine bad(st: Stack8, rem: u64) -> u64
    requires st.len <= 8u64 && st.other <= 8u64 && rem <= 16u64
    terminates by 9u64 * rem + st.len
{
    transition st.len == 0u64 {
        true -> 0u64,
        false -> {
            let nxt: Stack8 = Stack8 { len: st.len, other: 0u64 };
            transition nxt.other < st.len && 9u64 * rem + nxt.other < 9u64 * rem + st.len {
                true -> bad(nxt, rem),
                false -> 0u64
            }
        }
    }
}
""",
            2,
            b"bad(nxt, rem)",
        ),
        neg_case(
            "weighted-triple-unbounded-c-refused",
            b"""machine main() -> u8 { 42u8 }
machine bad(buf: @[u64], sp: u64, rem_u: u64, rem_e: u64) -> u64
    requires sp <= buf.length && rem_u <= 1048576u64 && rem_e <= 1048576u64
    terminates by 2u64 * rem_u + rem_e + sp
{
    transition sp == 0u64 {
        true -> 0u64,
        false -> bad(buf, sp - 1u64, rem_u, rem_e)
    }
}
""",
            1,
            b"machine bad(",
        ),
        neg_case(
            "weighted-triple-delta-exceeds-weight-refused",
            b"""machine main() -> u8 { 42u8 }
data StepRes [copy] { sp: u64; }
machine push2(buf: @[u64], sp: u64) -> StepRes
    requires sp <= buf.length
    ensures result.sp >= sp && result.sp <= buf.length
{
    StepRes { sp: sp }
}
machine bad(buf: @[u64], sp: u64, rem_u: u64, rem_e: u64) -> u64
    requires sp <= buf.length && buf.length <= 1048576u64 && rem_u <= 1048576u64 && rem_e <= 1048576u64
    terminates by 2u64 * rem_u + rem_e + sp
{
    transition rem_u == 0u64 {
        true -> 0u64,
        false -> {
            let step: StepRes = push2(buf, sp);
            let added: u64 = step.sp - sp;
            transition added == 2u64 {
                true -> bad(buf, step.sp, rem_u - 1u64, rem_e),
                false -> 0u64
            }
        }
    }
}
""",
            2,
            b"bad(buf, step.sp, rem_u - 1u64, rem_e)",
        ),
        neg_case(
            "weighted-triple-delta-reversed-sub-refused",
            b"""machine main() -> u8 { 42u8 }
machine bad(buf: @[u64], sp: u64, next_sp: u64, rem_u: u64, rem_e: u64) -> u64
    requires sp <= buf.length && next_sp <= buf.length && buf.length <= 1048576u64 && rem_u <= 1048576u64 && rem_e <= 1048576u64
    terminates by 2u64 * rem_u + rem_e + sp
{
    transition rem_u == 0u64 || next_sp > sp {
        true -> 0u64,
        false -> {
            let diff: u64 = sp - next_sp;
            transition diff == 1u64 && sp + 2u64 <= buf.length {
                true -> bad(buf, sp + 2u64, next_sp, rem_u - 1u64, rem_e),
                false -> 0u64
            }
        }
    }
}
""",
            2,
            b"bad(buf, sp + 2u64, next_sp, rem_u - 1u64, rem_e)",
        ),
        neg_case(
            "weighted-triple-delta-both-grow-refused",
            b"""machine main() -> u8 { 42u8 }
machine bad(a: u64, b: u64, c: u64) -> u64
    requires a <= 100u64 && b <= 100u64 && c <= 100u64
    terminates by 2u64 * a + b + c
{
    transition a > 0u64 && b < 100u64 && c < 100u64 {
        true -> bad(a - 1u64, b + 1u64, c + 1u64),
        false -> 0u64
    }
}
""",
            2,
            b"bad(a - 1u64, b + 1u64, c + 1u64)",
        ),
        neg_case(
            "weighted-triple-delta-mutable-step-refused",
            b"""machine main() -> u8 { 42u8 }
data StepRes [copy] { sp: u64; }
machine bad(buf: @[u64], sp: u64, rem_u: u64, rem_e: u64) -> u64
    requires sp <= buf.length && buf.length <= 1048576u64 && rem_u <= 1048576u64 && rem_e <= 1048576u64
    terminates by 2u64 * rem_u + rem_e + sp
{
    transition rem_u == 0u64 || sp + 3u64 > buf.length {
        true -> 0u64,
        false -> {
            mutable step: StepRes = StepRes { sp: sp + 1u64 };
            transition step.sp >= sp {
                true -> {
                    let added: u64 = step.sp - sp;
                    transition added == 1u64 {
                        true -> {
                            step.sp = sp + 3u64;
                            transition step.sp <= buf.length {
                                true -> bad(buf, step.sp, rem_u - 1u64, rem_e),
                                false -> 0u64
                            }
                        },
                        false -> 0u64
                    }
                },
                false -> 0u64
            }
        }
    }
}
""",
            2,
            b"bad(buf, step.sp, rem_u - 1u64, rem_e)",
        ),
    ]

    return (
        [
            ("weighted-pair-field-and-triple-delta",
             application_packet(pos_src.decode()), 42),
        ],
        neg_cases,
    )


def record_field_exit_i64_half_window_and_pos_shr_cases():
    from compiler_cases import application_packet

    def neg_case(name, src_bytes, expected_status, needle):
        pkt = application_packet(src_bytes.decode())
        return (name, pkt, (expected_status, 7 + src_bytes.index(needle)))

    pos_src = rb"""
data Stack8 [copy] {
    len: u64;
    top: u64;
}

machine stack_push(st: Stack8, val: u64) -> Stack8
    requires st.len <= 8u64
    ensures result.len <= 8u64
{
    transition (st.len) {
        0u64 -> Stack8 { len: 1u64, top: val },
        1u64 -> Stack8 { len: 2u64, top: val },
        _ -> st
    }
}

machine push_if(st: Stack8, val: u64, cond: bool) -> Stack8
    requires st.len <= 8u64
    ensures result.len <= 8u64
{
    transition cond {
        false -> st,
        true -> stack_push(st, val)
    }
}

machine pow2_loop(acc: i64, rem: u64) -> i64
    terminates by rem
{
    transition (rem == 0u64 || acc >= 4611686018427387904i64 || acc < 0i64) {
        true -> acc,
        false -> pow2_loop(acc + acc, rem - 1u64)
    }
}

machine half_i64_add_sub(a: i64, b: i64) -> i64 {
    transition (a >= -4611686018427387903i64 && a <= 4611686018427387903i64 && b >= -4611686018427387903i64 && b <= 4611686018427387903i64) {
        true -> {
            let s: i64 = a + b;
            let d: i64 = a - b;
            match s > d {
                true -> s,
                false -> d
            }
        },
        false -> 0i64
    }
}

machine shr_to_i64_guard(x: u64, imm: u64) -> i64 {
    transition imm >= 1u64 && imm <= 63u64 {
        true -> (x >> imm) as i64,
        false -> 0i64
    }
}

machine shr_to_i64_entry(x: u64, k: u64) -> i64
    requires k >= 1u64 && k <= 63u64
{
    (x >> k) as i64
}

machine shr_to_i64_widened(x: u64, k: u8) -> i64
    requires k >= 1u8 && k <= 63u8
{
    let ku: u64 = k as u64;
    (x >> ku) as i64
}

machine main() -> u8 {
    let s0: Stack8 = Stack8 { len: 0u64, top: 0u64 };
    let s1: Stack8 = push_if(s0, 9u64, true);
    let s2: Stack8 = push_if(s1, 11u64, false);
    let p: i64 = pow2_loop(1i64, 6u64);
    let hs: i64 = half_i64_add_sub(1000000000000i64, -500000000000i64);
    let sh1: i64 = shr_to_i64_guard(18446744073709551615u64, 60u64);
    let sh2: i64 = shr_to_i64_entry(18446744073709551615u64, 61u64);
    let sh3: i64 = shr_to_i64_widened(18446744073709551615u64, 62u8);
    match s2.len == 1u64 && p == 64i64 && hs == 1500000000000i64 && sh1 == 15i64 && sh2 == 7i64 && sh3 == 3i64 {
        true -> 42u8,
        _ -> 1u8
    }
}
"""

    neg_cases = [
        neg_case(
            "record-field-exit-param-unbounded-refused",
            b"""machine main() -> u8 { 42u8 }
data Stack8 [copy] { len: u64; }
machine bad(st: Stack8) -> Stack8
    ensures result.len <= 8u64
{
    st
}
""",
            2,
            b"ensures result.len <= 8u64",
        ),
        neg_case(
            "record-field-exit-param-too-wide-refused",
            b"""machine main() -> u8 { 42u8 }
data Stack8 [copy] { len: u64; }
machine bad(st: Stack8) -> Stack8
    requires st.len <= 9u64
    ensures result.len <= 8u64
{
    st
}
""",
            2,
            b"ensures result.len <= 8u64",
        ),
        neg_case(
            "record-field-exit-mutated-local-refused",
            b"""machine main() -> u8 { 42u8 }
data Stack8 [copy] { len: u64; }
machine bad(st: Stack8) -> Stack8
    requires st.len <= 8u64
    ensures result.len <= 8u64
{
    mutable tmp: Stack8 = st;
    tmp.len = 9u64;
    tmp
}
""",
            2,
            b"ensures result.len <= 8u64",
        ),
        neg_case(
            "i64-half-window-add-exceeds-hi-refused",
            b"""machine main() -> u8 { 42u8 }
machine bad(acc: i64) -> i64 {
    transition acc >= 0i64 && acc <= 4611686018427387904i64 {
        true -> acc + acc,
        false -> 0i64
    }
}
""",
            2,
            b"+ acc",
        ),
        neg_case(
            "i64-half-window-sub-exceeds-lo-refused",
            b"""machine main() -> u8 { 42u8 }
machine bad(a: i64, b: i64) -> i64 {
    transition a >= -4611686018427387904i64 && a <= 4611686018427387903i64 && b >= -4611686018427387903i64 && b <= 4611686018427387905i64 {
        true -> a - b,
        false -> 0i64
    }
}
""",
            2,
            b"- b",
        ),
        neg_case(
            "i64-half-window-missing-lower-refused",
            b"""machine main() -> u8 { 42u8 }
machine bad(acc: i64) -> i64 {
    transition acc < 4611686018427387904i64 {
        true -> acc + acc,
        false -> 0i64
    }
}
""",
            2,
            b"+ acc",
        ),
        neg_case(
            "pos-shr-zero-allowed-cast-i64-refused",
            b"""machine main() -> u8 { 42u8 }
machine bad(x: u64, imm: u64) -> i64 {
    transition imm <= 63u64 {
        true -> (x >> imm) as i64,
        false -> 0i64
    }
}
""",
            2,
            b"(x >> imm) as i64",
        ),
        neg_case(
            "pos-shr-mutable-shift-clobbered-refused",
            b"""machine main() -> u8 { 42u8 }
machine bad(x: u64, imm: u64) -> i64 {
    mutable s: u64 = imm;
    transition s >= 1u64 && s <= 63u64 {
        true -> {
            s = 0u64;
            (x >> s) as i64
        },
        false -> 0i64
    }
}
""",
            2,
            b"(x >> s) as i64",
        ),
        neg_case(
            "pos-shr-entry-zero-allowed-refused",
            b"""machine main() -> u8 { 42u8 }
machine bad(x: u64, k: u64) -> i64
    requires k <= 63u64
{
    (x >> k) as i64
}
""",
            2,
            b"(x >> k) as i64",
        ),
    ]

    return (
        [
            ("record-field-exit-i64-half-window-and-pos-shr",
             application_packet(pos_src.decode()), 42),
        ],
        neg_cases,
    )


def transitive_signed_range_and_signed_div_mod_cases():
    from compiler_cases import application_packet

    def neg_case(name, src_bytes, expected_status, needle):
        pkt = application_packet(src_bytes.decode())
        return (name, pkt, (expected_status, 7 + src_bytes.index(needle)))

    pos_src = b"""data Range [copy] {
    has: bool;
    min_v: i64;
    max_v: i64;
}

machine range_max_u64(ra: Range) -> u64 {
    transition ra.has && ra.min_v >= 0i64 && ra.max_v >= ra.min_v {
        true -> ra.max_v as u64,
        false -> 0u64
    }
}

machine strict_trans_signed(a: i64, b: i64) -> u64 {
    transition a > -2i64 && b > a {
        true -> b as u64,
        false -> 0u64
    }
}

machine upper_trans_signed(a: i64, b: i64) -> i64 {
    transition b <= 100i64 && a <= b && a >= -100i64 {
        true -> a + 10i64,
        false -> 0i64
    }
}

machine entry_trans_signed(lo: i64, hi: i64) -> u64
    requires lo >= 0i64
{
    transition hi >= lo {
        true -> hi as u64,
        false -> 0u64
    }
}

machine coeff_divisible_by(coeff: i64, divisor: i64) -> bool {
    transition divisor == 0i64 {
        true -> false,
        false -> {
            transition divisor == -1i64 {
                true -> true,
                false -> (coeff % divisor) == 0i64
            }
        }
    }
}

machine signed_div_rem_checks(a: i64, b: i64, c: i32, d: i32) -> i64 {
    let q1: i64 = a / 2i64;
    let r1: i64 = a % 2i64;
    let q2: i64 = match b > 0i64 {
        true -> a / b,
        false -> 0i64
    };
    let q3: i64 = match b < -1i64 {
        true -> a / b,
        false -> 0i64
    };
    let r2: i64 = match b < -1i64 {
        true -> a % b,
        false -> 0i64
    };
    let neg_div: i64 = match a != (-9223372036854775807i64 - 1i64) {
        true -> a / -1i64,
        false -> 0i64
    };
    let q32: i32 = match d != 0i32 && d != -1i32 {
        true -> c / d,
        false -> 0i32
    };
    let r32: i32 = c % -3i32;
    transition q1 == -3i64 && r1 == -1i64 && q2 == 0i64 && q3 == 3i64 &&
        r2 == -1i64 && neg_div == 7i64 && q32 == -3i32 && r32 == -1i32 {
        true -> 10i64,
        false -> 0i64
    }
}

machine main() -> u8 {
    let r: Range = Range { has: true, min_v: 3i64, max_v: 12i64 };
    let v1: u64 = range_max_u64(r);
    let v2: u64 = strict_trans_signed(-1i64, 5i64);
    let v3: i64 = upper_trans_signed(5i64, 20i64);
    let v4: u64 = entry_trans_signed(2i64, 7i64);
    let d1: bool = coeff_divisible_by(-12i64, 3i64);
    let d2: bool = coeff_divisible_by(-13i64, -4i64);
    let d3: bool = coeff_divisible_by(-9223372036854775807i64 - 1i64, -1i64);
    let s: i64 = signed_div_rem_checks(-7i64, -2i64, -7i32, 2i32);
    transition v1 == 12u64 && v2 == 5u64 && v3 == 15i64 && v4 == 7u64 &&
        d1 && !d2 && d3 && s == 10i64 {
        true -> 42u8,
        false -> 1u8
    }
}
"""

    neg_cases = [
        neg_case(
            "trans-signed-range-missing-peer-bound-refused",
            b"""data Range [copy] { has: bool; min_v: i64; max_v: i64; }
machine main() -> u8 { 42u8 }
machine bad(ra: Range) -> u64 {
    transition ra.has && ra.max_v >= ra.min_v {
        true -> ra.max_v as u64,
        false -> 0u64
    }
}
""",
            2,
            b"ra.max_v as u64",
        ),
        neg_case(
            "trans-signed-range-wrong-direction-refused",
            b"""data Range [copy] { has: bool; min_v: i64; max_v: i64; }
machine main() -> u8 { 42u8 }
machine bad(ra: Range) -> u64 {
    transition ra.has && ra.min_v >= 0i64 && ra.max_v <= ra.min_v {
        true -> ra.max_v as u64,
        false -> 0u64
    }
}
""",
            2,
            b"ra.max_v as u64",
        ),
        neg_case(
            "trans-signed-range-mutable-peer-clobbered-refused",
            b"""machine main() -> u8 { 42u8 }
machine bad(init_a: i64, b: i64) -> u64 {
    mutable a: i64 = init_a;
    transition a >= 0i64 {
        true -> {
            a = -5i64;
            transition b >= a {
                true -> b as u64,
                false -> 0u64
            }
        },
        false -> 0u64
    }
}
""",
            2,
            b"b as u64",
        ),
        neg_case(
            "signed-div-literal-zero-refused",
            b"""machine main() -> u8 { 42u8 }
machine bad(x: i64) -> i64 {
    x / 0i64
}
""",
            1,
            b"/ 0i64",
        ),
        neg_case(
            "signed-mod-literal-zero-refused",
            b"""machine main() -> u8 { 42u8 }
machine bad(x: i32) -> i32 {
    x % 0i32
}
""",
            1,
            b"% 0i32",
        ),
        neg_case(
            "signed-div-missing-neg-one-guard-refused",
            b"""machine main() -> u8 { 42u8 }
machine bad(x: i64, d: i64) -> i64 {
    transition d == 0i64 {
        true -> 0i64,
        false -> x / d
    }
}
""",
            2,
            b"/ d",
        ),
        neg_case(
            "signed-mod-missing-zero-guard-refused",
            b"""machine main() -> u8 { 42u8 }
machine bad(x: i64, d: i64) -> i64 {
    transition d == -1i64 {
        true -> 0i64,
        false -> x % d
    }
}
""",
            2,
            b"% d",
        ),
        neg_case(
            "signed-div-neg-one-unguarded-dividend-refused",
            b"""machine main() -> u8 { 42u8 }
machine bad(x: i64) -> i64 {
    x / -1i64
}
""",
            2,
            b"/ -1i64",
        ),
        neg_case(
            "signed-i32-div-missing-neg-one-refused",
            b"""machine main() -> u8 { 42u8 }
machine bad(x: i32, d: i32) -> i32 {
    transition d != 0i32 {
        true -> x / d,
        false -> 0i32
    }
}
""",
            2,
            b"/ d",
        ),
    ]

    return (
        [
            ("transitive-signed-range-and-signed-div-mod",
             application_packet(pos_src.decode()), 42),
        ],
        neg_cases,
    )


def conditional_result_field_and_machine_shadowing_cases():
    from compiler_cases import application_packet

    def neg_case(name, src_bytes, expected_status, needle):
        pkt = application_packet(src_bytes.decode())
        return (name, pkt, (expected_status, 7 + src_bytes.index(needle)))

    pos_src = b"""data Lookup [copy] {
    found: bool;
    position: u64;
}

machine find_in_prefix(items: @[u64], count: u64, target: u64) -> Lookup
    requires count <= items.length
    ensures !result.found || result.position < count
{
    scan(items, count, target, 0u64)

    machine scan(items: @[u64], count: u64, target: u64, idx: u64) -> Lookup
        requires count <= items.length && idx <= count
        ensures !result.found || result.position < count
        terminates by count - idx
    {
        transition idx < count {
            true -> match items[idx] == target {
                true -> Lookup { found: true, position: idx },
                false -> scan(items, count, target, idx + 1u64)
            },
            false -> Lookup { found: false, position: 0u64 }
        }
    }
}

machine find_in_slice(items: @[u64], target: u64) -> Lookup
    ensures !result.found || result.position < items.length
{
    scan(items, target, 0u64)

    machine scan(items: @[u64], target: u64, idx: u64) -> Lookup
        requires idx <= items.length
        ensures !result.found || result.position < items.length
        terminates by items.length - idx
    {
        transition idx < items.length {
            true -> match items[idx] == target {
                true -> Lookup { found: true, position: idx },
                false -> scan(items, target, idx + 1u64)
            },
            false -> Lookup { found: false, position: 0u64 }
        }
    }
}

machine read_pair(items: @[u64], count: u64, k1: u64, k2: u64) -> u64
    requires count <= items.length
{
    let lk1: Lookup = find_in_prefix(items, count, k1);
    let lk2: Lookup = find_in_slice(items, k2);
    match lk1.found && lk2.found {
        true -> {
            let a: u64 = items[lk1.position];
            let b: u64 = items[lk2.position];
            let rem: u64 = count - lk1.position;
            a +% b +% rem
        },
        false -> 0u64
    }
}

machine shifted(v: u64) -> u64 {
    v >> 1u64
}

machine use_shadowing(v: u64) -> u64 {
    let shifted: u64 = shifted(v);
    shifted +% 3u64
}

machine use_param_shadow(shifted: u64) -> u64 {
    shifted +% 2u64
}

machine main() -> u8 {
    let arr: [u64; 4] = [5u64, 10u64, 15u64, 20u64];
    let r1: u64 = read_pair(@arr[..], 3u64, 10u64, 15u64);
    let r2: u64 = use_shadowing(14u64);
    let r3: u64 = use_param_shadow(3u64);
    // r1 = 10 + 15 + (3 - 1) = 27; r2 = 7 + 3 = 10; r3 = 3 + 2 = 5 => 42
    transition r1 +% r2 +% r3 == 42u64 {
        true -> 42u8,
        false -> 1u8
    }
}
"""

    neg_cases = [
        neg_case(
            "cond-result-field-unguarded-index-refused",
            b"""data Lookup [copy] { found: bool; position: u64; }
machine main() -> u8 { 42u8 }
machine find(items: @[u64], count: u64) -> Lookup
    requires count <= items.length
    ensures !result.found || result.position < count
{
    Lookup { found: false, position: 0u64 }
}
machine bad(items: @[u64], count: u64) -> u64
    requires count <= items.length
{
    let lk: Lookup = find(items, count);
    items[lk.position]
}
""",
            2,
            b"items[lk.position]",
        ),
        neg_case(
            "cond-result-field-wrong-flag-polarity-refused",
            b"""data Lookup [copy] { found: bool; position: u64; }
machine main() -> u8 { 42u8 }
machine find(items: @[u64], count: u64) -> Lookup
    requires count <= items.length
    ensures !result.found || result.position < count
{
    Lookup { found: false, position: 0u64 }
}
machine bad(items: @[u64], count: u64) -> u64
    requires count <= items.length
{
    let lk: Lookup = find(items, count);
    match !lk.found {
        true -> items[lk.position],
        false -> 0u64
    }
}
""",
            2,
            b"items[lk.position]",
        ),
        neg_case(
            "cond-result-field-non-strict-index-refused",
            b"""data Lookup [copy] { found: bool; position: u64; }
machine main() -> u8 { 42u8 }
machine find(items: @[u64], count: u64) -> Lookup
    requires count <= items.length
    ensures !result.found || result.position <= count
{
    Lookup { found: false, position: 0u64 }
}
machine bad(items: @[u64], count: u64) -> u64
    requires count <= items.length
{
    let lk: Lookup = find(items, count);
    match lk.found {
        true -> items[lk.position],
        false -> 0u64
    }
}
""",
            2,
            b"items[lk.position]",
        ),
        neg_case(
            "cond-result-field-mutable-local-refused",
            b"""data Lookup [copy] { found: bool; position: u64; }
machine main() -> u8 { 42u8 }
machine find(items: @[u64], count: u64) -> Lookup
    requires count <= items.length
    ensures !result.found || result.position < count
{
    Lookup { found: false, position: 0u64 }
}
machine bad(items: @[u64], count: u64) -> u64
    requires count <= items.length
{
    mutable lk: Lookup = find(items, count);
    match lk.found {
        true -> items[lk.position],
        false -> 0u64
    }
}
""",
            2,
            b"items[lk.position]",
        ),
        neg_case(
            "cond-result-field-scalar-order-unguarded-refused",
            b"""data Lookup [copy] { found: bool; position: u64; }
machine main() -> u8 { 42u8 }
machine find(items: @[u64], count: u64) -> Lookup
    requires count <= items.length
    ensures !result.found || result.position < count
{
    Lookup { found: false, position: 0u64 }
}
machine bad(items: @[u64], count: u64) -> u64
    requires count <= items.length
{
    let lk: Lookup = find(items, count);
    count - lk.position
}
""",
            2,
            b"- lk.position",
        ),
        neg_case(
            "local-shadows-machine-call-refused",
            b"""machine main() -> u8 { 42u8 }
machine shifted(x: u64) -> u64 { x }
machine bad() -> u64 {
    let shifted: u64 = 1u64;
    shifted(2u64)
}
""",
            1,
            b"shifted(2u64)",
        ),
        neg_case(
            "param-shadows-machine-stmt-call-refused",
            b"""machine main() -> u8 { 42u8 }
machine bump() {}
machine bad(bump: u64) -> u64 {
    bump();
    bump
}
""",
            1,
            b"bump();",
        ),
    ]

    return (
        [
            ("conditional-result-field-and-machine-shadowing",
             application_packet(pos_src.decode()), 42),
        ],
        neg_cases,
    )


def scalar_alias_guard_unsigned_interval_and_narrow_signed_cases():
    from compiler_cases import application_packet

    def neg_case(name, src_bytes, expected_status, needle):
        pkt = application_packet(src_bytes.decode())
        return (name, pkt, (expected_status, 7 + src_bytes.index(needle)))

    pos_src = b"""
machine count_down(limit: u64, cur: u64) -> u64
    requires cur <= limit
    terminates?
{
    let next_cur: u64 = cur;
    match next_cur < limit {
        true -> {
            let rem: u64 = limit - cur;
            rem
        },
        false -> 0u64
    }
}

machine alias_local(a: u64, b: u64) -> u64
    requires a <= 100u64, b <= 100u64
{
    let base: u64 = a + 1u64;
    let snap: u64 = base;
    match snap <= b {
        true -> b - base,
        false -> 0u64
    }
}

machine need_len_16(buf: @[u8]) -> u64
    requires buf.length == 16u64
{
    buf[15u64] as u64
}

machine check_disj_len(buf: @[u8], flag: bool) -> u64 {
    match flag || buf.length != 16u64 {
        true -> 0u64,
        false -> need_len_16(buf)
    }
}

machine narrow_signed_ops(enc: u8) -> i8
    requires enc < 32u8
{
    let neg: bool = (enc & 16u8) != 0u8;
    let exp: u8 = (enc >> 2u8) & 3u8;
    let frac: u8 = enc & 3u8;
    match exp == 3u8 {
        true -> 0i8,
        false -> {
            let mag: u8 = match exp == 0u8 {
                true -> frac,
                false -> (4u8 + frac) << (exp - 1u8)
            };
            match neg {
                true -> 0i8 - (mag as i8),
                false -> mag as i8
            }
        }
    }
}

machine narrow_i8_i16_arith(x: i8, y: i16) -> i16
    requires x >= -10i8, x <= 10i8, y >= -100i16, y <= 100i16
{
    let prod: i8 = x * 3i8;
    let sum8: i8 = prod + 5i8;
    let q8: i8 = sum8 / 2i8;
    let scaled: i16 = (sum8 as i16) * 2i16;
    let diff16: i16 = (0i16 - y) + scaled;
    match q8 == -3i8 {
        true -> diff16,
        false -> 0i16
    }
}

machine main() -> u8 {
    let r1: u64 = count_down(10u64, 3u64);
    let r2: u64 = alias_local(4u64, 9u64);
    let arr: [u8; 16] = [
        0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8,
        0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 12u8
    ];
    let r3: u64 = check_disj_len(@arr[..], false);
    // enc = 16 | (2 << 2) | 3 = 27 => neg=true, exp=2, frac=3 => mag = (4+3)<<1 = 14 => -14i8
    let q_neg: i8 = narrow_signed_ops(27u8);
    // enc = (1 << 2) | 2 = 6 => neg=false, exp=1, frac=2 => mag = (4+2)<<0 = 6 => 6i8
    let q_pos: i8 = narrow_signed_ops(6u8);
    // x = -4 => prod=-12, sum8=-7, q8=-3, scaled=-14; y=-20 => 20 + (-14) = 6
    let r4: i16 = narrow_i8_i16_arith(-4i8, -20i16);
    transition r1 == 7u64 && r2 == 4u64 && r3 == 12u64 &&
        q_neg == -14i8 && q_pos == 6i8 && r4 == 6i16 {
        true -> 42u8,
        false -> 1u8
    }
}
"""

    neg_cases = [
        neg_case(
            "mutable-scalar-alias-guard-refused",
            b"""machine main() -> u8 { 42u8 }
machine bad(limit: u64, cur: u64) -> u64 {
    mutable next_cur: u64 = cur;
    match next_cur < limit {
        true -> limit - cur,
        false -> 0u64
    }
}
""",
            2,
            b"- cur",
        ),
        neg_case(
            "mutable-source-scalar-alias-guard-refused",
            b"""machine main() -> u8 { 42u8 }
machine bad(limit: u64, cur: u64) -> u64 {
    mutable base: u64 = cur;
    let snap: u64 = base;
    match snap < limit {
        true -> limit - base,
        false -> 0u64
    }
}
""",
            2,
            b"- base",
        ),
        neg_case(
            "unsigned-interval-only-lower-guard-refused",
            b"""machine main() -> u8 { 42u8 }
machine need_len_16(buf: @[u8]) -> u64
    requires buf.length == 16u64
{
    0u64
}
machine bad(buf: @[u8], flag: bool) -> u64 {
    match flag || buf.length < 16u64 {
        true -> 0u64,
        false -> need_len_16(buf)
    }
}
""",
            2,
            b"need_len_16(buf)",
        ),
        neg_case(
            "u8-to-i8-unguarded-cast-refused",
            b"""machine main() -> u8 { 42u8 }
machine bad(x: u8) -> i8 {
    x as i8
}
""",
            2,
            b"x as i8",
        ),
        neg_case(
            "u8-to-i8-128-cast-refused",
            b"""machine main() -> u8 { 42u8 }
machine bad(x: u8) -> i8
    requires x <= 128u8
{
    x as i8
}
""",
            2,
            b"x as i8",
        ),
        neg_case(
            "u16-to-i16-32768-cast-refused",
            b"""machine main() -> u8 { 42u8 }
machine bad(x: u16) -> i16
    requires x <= 32768u16
{
    x as i16
}
""",
            2,
            b"x as i16",
        ),
        neg_case(
            "i8-sub-from-zero-min-refused",
            b"""machine main() -> u8 { 42u8 }
machine bad(x: i8) -> i8 {
    0i8 - x
}
""",
            2,
            b"- x",
        ),
        neg_case(
            "i8-add-overflow-refused",
            b"""machine main() -> u8 { 42u8 }
machine bad(x: i8) -> i8
    requires x <= 100i8
{
    x + 30i8
}
""",
            2,
            b"+ 30i8",
        ),
        neg_case(
            "i8-mul-overflow-refused",
            b"""machine main() -> u8 { 42u8 }
machine bad(x: i8, y: i8) -> i8
    requires x >= -12i8, x <= 12i8, y >= -12i8, y <= 12i8
{
    x * y
}
""",
            2,
            b"* y",
        ),
        neg_case(
            "i8-div-neg1-unguarded-min-refused",
            b"""machine main() -> u8 { 42u8 }
machine bad(x: i8) -> i8 {
    x / -1i8
}
""",
            2,
            b"/ -1i8",
        ),
    ]

    return (
        [
            ("scalar-alias-guard-unsigned-interval-and-narrow-signed",
             application_packet(pos_src.decode()), 42),
        ],
        neg_cases,
    )


def alias_rank_guarded_div_mod_and_affine_discard_cases():
    from compiler_cases import application_packet

    def neg_case(name, src_bytes, expected_status, needle):
        pkt = application_packet(src_bytes.decode())
        return (name, pkt, (expected_status, 7 + src_bytes.index(needle)))

    pos_src = b"""
data Scratch {
    buf: [u64; 4];
    len: u64;
}

machine make_scratch(v: u64) -> Scratch {
    Scratch { buf: [v, v, v, v], len: 4u64 }
}

machine walk_alias(cnt: u64, idx: u64) -> u64
    requires idx <= cnt, cnt <= 100u64
    terminates by cnt - idx
{
    let next_idx: u64 = idx;
    transition next_idx < cnt {
        true -> {
            _ = make_scratch(next_idx);
            walk_alias(cnt, next_idx + 1u64)
        },
        false -> next_idx
    }
}

machine need_at_most_64(x: u64) -> u64
    requires x <= 64u64
{
    x
}

machine need_at_least_2(x: u64) -> u64
    requires x >= 2u64
{
    x
}

machine guarded_quot_and_rem(n: u64, width: u16) -> u64 {
    let words: u64 = ((width as u64) + 63u64) / 64u64;
    match width == 0u16 || words == 0u64 || n / words > 64u64 || n / words < 2u64 {
        true -> 0u64,
        false -> {
            let q: u64 = n / words;
            let a: u64 = need_at_most_64(q);
            let b: u64 = need_at_least_2(q);
            let r: u64 = match n % words <= 64u64 {
                true -> need_at_most_64(n % words),
                false -> 0u64
            };
            a +% b +% r
        }
    }
}

machine main() -> u8 {
    _ = make_scratch(7u64);
    let r1: u64 = walk_alias(12u64, 2u64);
    // width=100 => words=(100+63)/64=2 => 15/2=7 (a=7, b=7), 15%2=1 (r=1) => 15
    let r2: u64 = guarded_quot_and_rem(15u64, 100u16);
    transition r1 == 12u64 && r2 == 15u64 {
        true -> 42u8,
        false -> 1u8
    }
}
"""

    neg_cases = [
        neg_case(
            "mutable-alias-rank-guard-refused",
            b"""machine main() -> u8 { 42u8 }
machine bad(cnt: u64, idx: u64) -> u64
    requires idx <= cnt
    terminates by cnt - idx
{
    mutable next_idx: u64 = idx;
    transition next_idx < cnt {
        true -> bad(cnt, next_idx + 1u64),
        false -> cnt
    }
}
""",
            2,
            b"bad(cnt, next_idx + 1u64)",
        ),
        neg_case(
            "alias-rank-unguarded-refused",
            b"""machine main() -> u8 { 42u8 }
machine bad(cnt: u64, idx: u64) -> u64
    requires idx <= cnt
    terminates by cnt - idx
{
    let next_idx: u64 = idx;
    transition next_idx <= cnt {
        true -> bad(cnt, next_idx + 1u64),
        false -> cnt
    }
}
""",
            2,
            b"+ 1u64",
        ),
        neg_case(
            "div-guard-too-loose-ceiling-refused",
            b"""machine main() -> u8 { 42u8 }
machine need_64(x: u64) -> u64 requires x <= 64u64 { x }
machine bad(n: u64, d: u64) -> u64
    requires d >= 1u64
{
    match n / d > 65u64 {
        true -> 0u64,
        false -> {
            let q: u64 = n / d;
            need_64(q)
        }
    }
}
""",
            2,
            b"need_64(q)",
        ),
        neg_case(
            "div-guard-wrong-divisor-refused",
            b"""machine main() -> u8 { 42u8 }
machine need_64(x: u64) -> u64 requires x <= 64u64 { x }
machine bad(n: u64, d1: u64, d2: u64) -> u64
    requires d1 >= 1u64, d2 >= 1u64
{
    match n / d1 > 64u64 {
        true -> 0u64,
        false -> {
            let q: u64 = n / d2;
            need_64(q)
        }
    }
}
""",
            2,
            b"need_64(q)",
        ),
        neg_case(
            "div-guard-mutable-divisor-refused",
            b"""machine main() -> u8 { 42u8 }
machine need_64(x: u64) -> u64 requires x <= 64u64 { x }
machine bad(n: u64, init: u64) -> u64 {
    mutable d: u64 = init;
    match d == 0u64 || n / d > 64u64 {
        true -> 0u64,
        false -> {
            let q: u64 = n / d;
            need_64(q)
        }
    }
}
""",
            2,
            b"need_64(q)",
        ),
        neg_case(
            "div-guard-wrong-operator-mod-vs-div-refused",
            b"""machine main() -> u8 { 42u8 }
machine need_64(x: u64) -> u64 requires x <= 64u64 { x }
machine bad(n: u64, d: u64) -> u64
    requires d >= 1u64
{
    match n % d > 64u64 {
        true -> 0u64,
        false -> {
            let q: u64 = n / d;
            need_64(q)
        }
    }
}
""",
            2,
            b"need_64(q)",
        ),
        neg_case(
            "discard-linear-record-call-refused",
            b"""data Token [linear] { id: u64; }
machine main() -> u8 { 42u8 }
machine make_tok() -> Token { Token { id: 1u64 } }
machine bad() -> u8 {
    _ = make_tok();
    0u8
}
""",
            2,
            b"machine make_tok()",
        ),
        neg_case(
            "discard-non-call-affine-refused",
            b"""data Scratch { x: u64; }
machine main() -> u8 { 42u8 }
machine bad() -> u8 {
    let s: Scratch = Scratch { x: 1u64 };
    _ = s;
    0u8
}
""",
            2,
            b"machine bad()",
        ),
    ]

    return (
        [
            ("alias-rank-guarded-div-mod-and-affine-discard",
             application_packet(pos_src.decode()), 42),
        ],
        neg_cases,
    )


def slice_len_div_and_wide_const_signed_cases():
    from compiler_cases import application_packet

    def neg_case(name, src_bytes, expected_status, needle):
        pkt = application_packet(src_bytes.decode())
        return (name, pkt, (expected_status, 7 + src_bytes.index(needle)))

    pos_src = b"""const SAFE_I64_LIMIT: i64 = 4611686018427387903i64;
const SMALL_I64: i64 = 42i64;

machine need_64(x: u64) -> u64
    requires x <= 64u64
{
    x
}

machine touch_buf(buf: @mutable [u64]) -> u64 {
    match buf.length > 0u64 {
        true -> {
            buf[0u64] = 9u64;
            buf[0u64]
        },
        false -> 0u64
    }
}

machine guarded_slice_len_div(
    literals: @[u64],
    words: u64,
    buf: @mutable [u64]
) -> u64 {
    match words == 0u64 || literals.length / words > 64u64 {
        true -> 0u64,
        false -> {
            let count: u64 = literals.length / words;
            let touched: u64 = touch_buf(buf);
            let checked: u64 = need_64(count);
            match checked <= 64u64 && touched <= 64u64 {
                true -> checked + touched,
                false -> 0u64
            }
        }
    }
}

machine guarded_mut_slice_len_div(
    buf: @mutable [u64],
    words: u64
) -> u64 {
    match words == 0u64 || buf.length / words > 64u64 {
        true -> 0u64,
        false -> {
            let count: u64 = buf.length / words;
            _ = touch_buf(buf);
            need_64(count)
        }
    }
}

machine guarded_sub_index(
    a: @[u64],
    b: @[u64],
    flags: @mutable [bool],
    flen: u64,
    x: u64
) -> u64 {
    match x >= a.length || x >= b.length || flen == 0u64 || flen > flags.length {
        true -> 0u64,
        false ->
            match flen <= 1u64 {
                true -> 0u64,
                false -> {
                    let top: bool = flags[flen - 1u64];
                    flags[flen - 2u64] = top;
                    match flags[flen - 2u64] {
                        true -> 1u64,
                        false -> 0u64
                    }
                }
            }
    }
}

machine wide_pos_to_i64(mag: u64) -> i64 {
    match mag == 0u64 || mag > (SAFE_I64_LIMIT as u64) {
        true -> 0i64,
        false -> mag as i64
    }
}

machine wide_neg_and_add(a: i64, b: i64) -> i64 {
    match a < -SAFE_I64_LIMIT || a > SAFE_I64_LIMIT || b < -SAFE_I64_LIMIT || b > SAFE_I64_LIMIT {
        true -> 0i64,
        false -> {
            let na: i64 = -a;
            match na >= -SAFE_I64_LIMIT && na <= SAFE_I64_LIMIT {
                true -> na + b,
                false -> 0i64
            }
        }
    }
}

machine main() -> u8 {
    let lits: [u64; 6] = [1u64, 2u64, 3u64, 4u64, 5u64, 6u64];
    mutable buf: [u64; 4] = [0u64, 0u64, 0u64, 0u64];
    let r1: u64 = guarded_slice_len_div(@lits[..], 2u64, @mutable buf[..]);
    let r2: u64 = guarded_mut_slice_len_div(@mutable buf[..], 2u64);
    mutable flags: [bool; 3] = [false, false, true];
    let r3: u64 = guarded_sub_index(@lits[..], @lits[..], @mutable flags[..], 3u64, 0u64);
    let r4: i64 = wide_pos_to_i64(1000000000000u64);
    let r5: i64 = wide_neg_and_add(-1000000000000i64, 500000000000i64);
    let r6: u8 = SMALL_I64 as u8;
    match r1 == 12u64 && r2 == 2u64 && r3 == 1u64 && r4 == 1000000000000i64 && r5 == 1500000000000i64 && r6 == 42u8 {
        true -> 42u8,
        false -> 1u8
    }
}
"""

    neg_cases = [
        neg_case(
            "slice-len-div-guard-wrong-slice-refused",
            b"""machine main() -> u8 { 42u8 }
machine need_64(x: u64) -> u64 requires x <= 64u64 { x }
machine bad(a: @[u64], b: @[u64], words: u64) -> u64 {
    match words == 0u64 || a.length / words > 64u64 {
        true -> 0u64,
        false -> {
            let count: u64 = b.length / words;
            need_64(count)
        }
    }
}
""",
            2,
            b"need_64(count)",
        ),
        neg_case(
            "slice-len-div-guard-mutable-divisor-refused",
            b"""machine main() -> u8 { 42u8 }
machine need_64(x: u64) -> u64 requires x <= 64u64 { x }
machine bad(a: @[u64], init: u64) -> u64 {
    mutable words: u64 = init;
    match words == 0u64 || a.length / words > 64u64 {
        true -> 0u64,
        false -> {
            words = 1u64;
            let count: u64 = a.length / words;
            need_64(count)
        }
    }
}
""",
            2,
            b"need_64(count)",
        ),
        neg_case(
            "slice-len-div-guard-off-by-one-refused",
            b"""machine main() -> u8 { 42u8 }
machine need_64(x: u64) -> u64 requires x <= 64u64 { x }
machine bad(a: @[u64], words: u64) -> u64 {
    match words == 0u64 || a.length / words > 65u64 {
        true -> 0u64,
        false -> {
            let count: u64 = a.length / words;
            need_64(count)
        }
    }
}
""",
            2,
            b"need_64(count)",
        ),
        neg_case(
            "wide-i64-const-neg-cast-to-u64-refused",
            b"""const NEG_WIDE: i64 = -4611686018427387903i64;
machine main() -> u8 { 42u8 }
machine bad() -> u64 {
    NEG_WIDE as u64
}
""",
            2,
            b"NEG_WIDE as u64",
        ),
        neg_case(
            "wide-i64-const-overflow-u32-cast-refused",
            b"""const BIG_WIDE: i64 = 4611686018427387903i64;
machine main() -> u8 { 42u8 }
machine bad() -> u32 {
    BIG_WIDE as u32
}
""",
            2,
            b"BIG_WIDE as u32",
        ),
        neg_case(
            "wide-i64-const-negate-i64-min-refused",
            b"""const MIN64: i64 = -9223372036854775808i64;
machine main() -> u8 { 42u8 }
machine bad() -> i64 {
    -MIN64
}
""",
            2,
            b"-MIN64",
        ),
        neg_case(
            "wide-u64-guard-exceeds-i64-max-cast-refused",
            b"""const TOO_BIG: u64 = 10000000000000000000u64;
machine main() -> u8 { 42u8 }
machine bad(mag: u64) -> i64 {
    match mag > TOO_BIG {
        true -> 0i64,
        false -> mag as i64
    }
}
""",
            2,
            b"mag as i64",
        ),
        neg_case(
            "slice-sub-index-zero-underflow-refused",
            b"""machine main() -> u8 { 42u8 }
machine bad(flags: @[bool], flen: u64) -> bool {
    match flen > flags.length {
        true -> false,
        false -> flags[flen - 1u64]
    }
}
""",
            2,
            b"- 1u64",
        ),
    ]

    return (
        [
            ("slice-len-div-and-wide-const-signed",
             application_packet(pos_src.decode()), 42),
        ],
        neg_cases,
    )


def signed_sub_sign_subword_sum_and_slice_guard_cases():
    from compiler_cases import application_packet

    def neg_case(name, src, code, marker):
        pkt = application_packet(src.decode())
        return (name, pkt, (code, 7 + src.index(marker)))

    pos_src = b"""const SIGN_BIT_U64: u64 = 9223372036854775808u64;
const MAX_U64: u64 = 18446744073709551615u64;

machine reinterpret_u64_to_i64(bits: u64) -> i64 {
    match bits < SIGN_BIT_U64 {
        true -> bits as i64,
        false -> {
            let negative_offset: u64 = MAX_U64 - bits;
            let negative_base: i64 = -1i64;
            negative_base - (negative_offset as i64)
        }
    }
}

machine sub_neg_i8(a: i8, b: i8) -> i8
    requires a <= -1i8 && b <= 0i8
{
    a - b
}

machine add_opp_i64(a: i64, b: i64) -> i64
    requires a >= 0i64 && b <= 0i64
{
    a + b
}

machine add_opp_i8(a: i8, b: i8) -> i8
    requires a <= 0i8 && b >= 0i8
{
    a + b
}

machine trailing_ones_u64(value: u64) -> u8 {
    step(value, 0u8, 64u8)

    machine step(cur: u64, acc: u8, rem: u8) -> u8
        requires acc <= 64u8 && rem <= 64u8 && acc + rem <= 64u8
        terminates by rem
    {
        match rem == 0u8 || (cur & 1u64) == 0u64 {
            true -> acc,
            false -> step(cur >> 1u64, acc + 1u8, rem - 1u8)
        }
    }
}

machine subword_u16_const(a: u16, b: u16) -> u16
    requires a <= 1000u16 && b <= 1000u16 && a + b <= 1000u16
{
    a + b
}

machine work_window_sum(work: @[u64], top: u64, p1: u64, p2: u64, p3: u64, p4: u64) -> u64 {
    match work.length >= 4u64 && top <= work.length - 4u64 && p1 <= p2 && p3 <= p4 {
        true -> (work[top + 1u64] & 1023u64) + (work[top + 2u64] & 1023u64) + (work[top + 3u64] & 1023u64),
        false -> 0u64
    }
}

machine succ_mid_read(s: @[u64], a: u64, mid: u64) -> u64
    requires a < mid && mid < s.length
{
    s[a + 1u64]
}

machine main() -> u8 {
    let i_min: i64 = reinterpret_u64_to_i64(SIGN_BIT_U64);
    let i_neg42: i64 = reinterpret_u64_to_i64(MAX_U64 - 41u64);
    let i_pos7: i64 = reinterpret_u64_to_i64(7u64);
    let s8: i8 = sub_neg_i8(-1i8, -128i8);
    let a64: i64 = add_opp_i64(9223372036854775807i64, -9223372036854775765i64);
    let a8: i8 = add_opp_i8(-128i8, 127i8);
    let ones: u8 = trailing_ones_u64(31u64);
    let u16c: u16 = subword_u16_const(600u16, 400u16);
    let arr: [u64; 5] = [10u64, 11u64, 12u64, 13u64, 14u64];
    let wsum: u64 = work_window_sum(@arr[0..5], 1u64, 0u64, 1u64, 2u64, 3u64);
    let smid: u64 = succ_mid_read(@arr[0..5], 1u64, 3u64);
    match i_min == -9223372036854775808i64 &&
        i_neg42 == -42i64 &&
        i_pos7 == 7i64 &&
        s8 == 127i8 &&
        a64 == 42i64 &&
        a8 == -1i8 &&
        ones == 5u8 &&
        u16c == 1000u16 &&
        wsum == 39u64 &&
        smid == 12u64 {
        true -> 42u8,
        false -> 1u8
    }
}
"""

    neg_cases = [
        neg_case(
            "signed-sub-left-neg2-minus-nonneg-refused",
            b"""machine main() -> u8 { 42u8 }
machine bad(a: i64, b: i64) -> i64
    requires a >= -2i64 && b >= 0i64
{
    a - b
}
""",
            2,
            b"- b",
        ),
        neg_case(
            "signed-sub-zero-minus-nonpos-refused",
            b"""machine main() -> u8 { 42u8 }
machine bad(a: i8, b: i8) -> i8
    requires a <= 0i8 && b <= 0i8
{
    a - b
}
""",
            2,
            b"- b",
        ),
        neg_case(
            "signed-add-both-nonneg-refused",
            b"""machine main() -> u8 { 42u8 }
machine bad(a: i64, b: i64) -> i64
    requires a >= 0i64 && b >= 0i64
{
    a + b
}
""",
            2,
            b"+ b",
        ),
        neg_case(
            "signed-add-both-nonpos-refused",
            b"""machine main() -> u8 { 42u8 }
machine bad(a: i8, b: i8) -> i8
    requires a <= 0i8 && b <= 0i8
{
    a + b
}
""",
            2,
            b"+ b",
        ),
        neg_case(
            "subword-u8-sum-entry-violated-call-refused",
            b"""machine main() -> u8 { 42u8 }
machine need(acc: u8, rem: u8) -> u8
    requires acc <= 64u8 && rem <= 64u8 && acc + rem <= 64u8
{
    acc + rem
}
machine bad() -> u8 {
    need(40u8, 30u8)
}
""",
            2,
            b"need(40u8, 30u8)",
        ),
        neg_case(
            "subword-u8-sum-entry-not-preserved-rec-refused",
            b"""machine main() -> u8 { 42u8 }
machine bad(acc: u8, rem: u8) -> u8
    requires acc <= 64u8 && rem <= 64u8 && acc + rem <= 64u8
    terminates by rem
{
    match rem == 0u8 || acc >= 63u8 {
        true -> acc,
        false -> bad(acc + 2u8, rem - 1u8)
    }
}
""",
            2,
            b"bad(acc + 2u8, rem - 1u8)",
        ),
        neg_case(
            "subword-u16-sum-entry-violated-call-refused",
            b"""machine main() -> u8 { 42u8 }
machine need(a: u16, b: u16) -> u16
    requires a <= 1000u16 && b <= 1000u16 && a + b <= 1000u16
{
    a + b
}
machine bad() -> u16 {
    need(600u16, 401u16)
}
""",
            2,
            b"need(600u16, 401u16)",
        ),
        neg_case(
            "slice-offset-guard-too-tight-refused",
            b"""machine main() -> u8 { 42u8 }
machine bad(work: @[u64], top: u64) -> u64 {
    match work.length >= 3u64 && top <= work.length - 3u64 {
        true -> work[top + 3u64],
        false -> 0u64
    }
}
""",
            2,
            b"work[top + 3u64]",
        ),
        neg_case(
            "u64-sub-floor-off-by-one-to-i64-refused",
            b"""const MAX_U64: u64 = 18446744073709551615u64;
const ONE_BELOW_SIGN: u64 = 9223372036854775807u64;
machine main() -> u8 { 42u8 }
machine bad(bits: u64) -> i64 {
    match bits < ONE_BELOW_SIGN {
        true -> 0i64,
        false -> {
            let off: u64 = MAX_U64 - bits;
            off as i64
        }
    }
}
""",
            2,
            b"off as i64",
        ),
    ]

    return (
        [
            ("signed-sub-sign-subword-sum-and-slice-guard",
             application_packet(pos_src.decode()), 42),
        ],
        neg_cases,
    )


def add_pair_wide_exit_lower_and_split_cancel_cases():
    def neg_case(name, src, status, needle):
        pkt, _, _, rows = encode([("app", 1)], [], [(0, src)], 0, b"main", paths=["main.omg"])
        return (name, pkt, (status, rows[0][1] + src.index(needle)))

    pos_src = b"""const MAX_PATH: u64 = 4u64;
const WIDE_CAP: u64 = 5000000000u64;

data PathLen [copy] {
    len: u64;
}

machine popcount_step(mask: u64, bit: u64, acc: u64) -> u64
    requires bit <= 64u64 && acc <= bit
    ensures result <= 64u64
    terminates by 64u64 - bit
{
    transition bit < 64u64 {
        false -> acc,
        true -> {
            let inc: u64 = match (mask & (1u64 << bit)) != 0u64 {
                true -> 1u64,
                _ -> 0u64
            };
            popcount_step(mask, bit + 1u64, acc + inc)
        }
    }
}

machine commuted_add_need(x: u64, y: u64) -> u64
    requires x <= y
{ x }

machine strict_add_need(x: u64, y: u64) -> u64
    requires x < y
{ x }

machine test_add_pairs(kept: u64, idx: u64, flag: bool) -> u64
    requires idx <= 10u64 && kept <= idx
{
    let inc: u64 = match flag { true -> 1u64, false -> 0u64 };
    let a: u64 = commuted_add_need(inc + kept, idx + 1u64);
    match kept < idx {
        true ->
            match a == 3u64 && strict_add_need(kept + inc, idx + 1u64) == 3u64 {
                true -> 6u64,
                false -> 0u64
            },
        false -> a
    }
}

machine sat_add_u64(a: u64, b: u64) -> u64
    ensures result >= a
{
    match a <= 18446744073709551615u64 - b {
        true -> a + b,
        false -> 18446744073709551615u64
    }
}

machine clamp_wide_ge(a: u64) -> u64
    requires a <= WIDE_CAP
    ensures result >= a
{
    match a < 10u64 {
        true -> a + 1u64,
        false -> WIDE_CAP
    }
}

machine clamp_wide_gt(a: u64) -> u64
    requires a < WIDE_CAP
    ensures result > a
{
    WIDE_CAP
}

machine need_split(src_len: u64, suffix_len: u64) -> u64
    requires src_len <= MAX_PATH
    requires suffix_len <= MAX_PATH - src_len
{
    src_len + suffix_len
}

machine transport_len(loc: PathLen, source: PathLen) -> u64 {
    match loc.len > MAX_PATH || source.len > loc.len {
        true -> 0u64,
        false -> {
            let suffix_len: u64 = loc.len - source.len;
            need_split(source.len, suffix_len)
        }
    }
}

machine main() -> u8 {
    let pc: u64 = popcount_step(15u64, 0u64, 0u64);
    let ap: u64 = test_add_pairs(2u64, 3u64, true);
    let sa: u64 = sat_add_u64(18446744073709551610u64, 20u64);
    let cw1: u64 = clamp_wide_ge(100u64);
    let cw2: u64 = clamp_wide_gt(100u64);
    let tl: u64 = transport_len(PathLen { len: 4u64 }, PathLen { len: 1u64 });
    match pc == 4u64 && ap == 6u64 && sa == 18446744073709551615u64 && cw1 == WIDE_CAP && cw2 == WIDE_CAP && tl == 4u64 {
        true -> 42u8,
        false -> 1u8
    }
}
"""

    neg_cases = [
        neg_case(
            "add-pair-exceeds-rhs-refused",
            b"""machine main() -> u8 { 42u8 }
machine need_le(x: u64, y: u64) -> u64 requires x <= y { x }
machine bad(kept: u64, idx: u64, flag: bool) -> u64
    requires idx <= 10u64 && kept <= idx
{
    let inc: u64 = match flag { true -> 2u64, false -> 0u64 };
    need_le(kept + inc, idx + 1u64)
}
""",
            2,
            b"need_le(kept + inc",
        ),
        neg_case(
            "add-pair-strict-needs-strict-operand-refused",
            b"""machine main() -> u8 { 42u8 }
machine need_lt(x: u64, y: u64) -> u64 requires x < y { x }
machine bad(kept: u64, idx: u64, flag: bool) -> u64
    requires idx <= 10u64 && kept <= idx
{
    let inc: u64 = match flag { true -> 1u64, false -> 0u64 };
    need_lt(kept + inc, idx + 1u64)
}
""",
            2,
            b"need_lt(kept + inc",
        ),
        neg_case(
            "add-pair-mutable-snapshot-refused",
            b"""machine main() -> u8 { 42u8 }
machine need_le(x: u64, y: u64) -> u64 requires x <= y { x }
machine bad(init: u64, idx: u64) -> u64
    requires init <= 10u64 && idx <= 10u64
{
    mutable kept: u64 = init;
    match kept <= 10u64 {
        true -> {
            let s: u64 = kept + 1u64;
            kept = 0u64;
            match kept <= idx {
                true -> need_le(s, idx + 1u64),
                false -> 0u64
            }
        },
        false -> 0u64
    }
}
""",
            2,
            b"need_le(s",
        ),
        neg_case(
            "wide-exit-lower-strict-u64-max-refused",
            b"""machine main() -> u8 { 42u8 }
machine bad(a: u64) -> u64
    ensures result > a
{
    18446744073709551615u64
}
""",
            2,
            b"ensures result > a",
        ),
        neg_case(
            "wide-exit-lower-unguarded-below-max-refused",
            b"""machine main() -> u8 { 42u8 }
machine bad(a: u64) -> u64
    ensures result >= a
{
    5000000000u64
}
""",
            2,
            b"ensures result >= a",
        ),
        neg_case(
            "wide-exit-lower-signed-neg-wide-refused",
            b"""machine main() -> u8 { 42u8 }
machine bad(a: i64) -> i64
    ensures result >= a
{
    -4611686018427387903i64
}
""",
            2,
            b"ensures result >= a",
        ),
        neg_case(
            "split-cancel-wrong-subtrahend-refused",
            b"""const MAX_PATH: u64 = 4u64;
data PathLen [copy] { len: u64; }
machine main() -> u8 { 42u8 }
machine need_split(src_len: u64, suffix_len: u64) -> u64
    requires src_len <= MAX_PATH
    requires suffix_len <= MAX_PATH - src_len
{ src_len + suffix_len }
machine bad(loc: PathLen, source: PathLen, dest: PathLen) -> u64 {
    match loc.len > MAX_PATH || source.len > loc.len || dest.len > MAX_PATH {
        true -> 0u64,
        false -> {
            let suffix_len: u64 = loc.len - source.len;
            need_split(dest.len, suffix_len)
        }
    }
}
""",
            2,
            b"need_split(dest.len",
        ),
        neg_case(
            "split-cancel-unguarded-minuend-refused",
            b"""const MAX_PATH: u64 = 4u64;
data PathLen [copy] { len: u64; }
machine main() -> u8 { 42u8 }
machine need_split(src_len: u64, suffix_len: u64) -> u64
    requires src_len <= MAX_PATH
    requires suffix_len <= MAX_PATH - src_len
{ src_len + suffix_len }
machine bad(loc: PathLen, source: PathLen) -> u64 {
    match source.len > MAX_PATH || source.len > loc.len {
        true -> 0u64,
        false -> {
            let suffix_len: u64 = loc.len - source.len;
            need_split(source.len, suffix_len)
        }
    }
}
""",
            2,
            b"need_split(source.len",
        ),
    ]

    return (
        [
            ("add-pair-wide-exit-lower-and-split-cancel",
             encode([("app", 1)], [], [(0, pos_src)], 0, b"main", paths=["main.omg"])[0], 42),
        ],
        neg_cases,
    )


def const_expr_array_lengths_and_subword_varsum_cases():
    from compiler_cases import application_packet

    def neg_case(name, src, code, marker):
        pkt = application_packet(src.decode())
        return (name, pkt, (code, 7 + src.index(marker)))

    pos_src = b"""const N: u64 = 3u64;
const M: u8 = 2u8;
const TABLE: [u8; N * 2 + 1] = [10u8, 20u8, 30u8, 40u8, 50u8, 60u8, 70u8];

data Frame {
    moves: [u64; N * 4];
    header: [u8; (M + 1u8) * 2];
    tail: [u8; 12 - N * 2];
}

machine add_u16_cap(a: u16, b: u16, cap: u16) -> u16
    requires a <= cap && b <= cap && a + b <= cap
{
    a + b
}

machine add_u8_cap(a: u8, b: u8, cap: u8) -> u8
    requires a <= cap && b <= cap && a + b <= cap
{
    a + b
}

machine step_u16_cap(acc: u16, rem: u16, cap: u16) -> u16
    requires acc <= cap && rem <= cap && acc + rem <= cap
    terminates by rem
{
    match rem == 0u16 || acc >= cap {
        true -> acc,
        false -> step_u16_cap(acc + 1u16, rem - 1u16, cap)
    }
}

machine main() -> u8 {
    let f: Frame = Frame {
        moves: [1u64, 2u64, 3u64, 4u64, 5u64, 6u64, 7u64, 8u64, 9u64, 10u64, 11u64, 12u64],
        header: [1u8, 2u8, 3u8, 4u8, 5u8, 6u8],
        tail: [6u8, 5u8, 4u8, 3u8, 2u8, 1u8]
    };
    let buf: [u8; (24 - 4) / 2] = [1u8, 2u8, 3u8, 4u8, 5u8, 6u8, 7u8, 8u8, 9u8, 10u8];
    let grid: [[u8; M + 1]; 2 * 2] = [
        [1u8, 2u8, 3u8],
        [4u8, 5u8, 6u8],
        [7u8, 8u8, 9u8],
        [10u8, 11u8, 12u8]
    ];
    let row: [u8; M + 1] = grid[3];
    let s16: u16 = add_u16_cap(120u16, 80u16, 200u16);
    let s8: u8 = add_u8_cap(20u8, 22u8, 42u8);
    let r16: u16 = step_u16_cap(10u16, 5u16, 15u16);
    match TABLE[6] == 70u8 &&
        f.moves[11] == 12u64 &&
        f.header[5] == 6u8 &&
        f.tail[0] == 6u8 &&
        buf[9] == 10u8 &&
        row[2] == 12u8 &&
        s16 == 200u16 &&
        s8 == 42u8 &&
        r16 == 15u16 {
        true -> 42u8,
        false -> 1u8
    }
}
"""

    qual_defs = b"""public const BASE: u64 = 2u64;
public const PAD: u64 = 1u64;
"""
    qual_main = b"""use {defs}/defs.omg as d;

const QTABLE: [u8; |d|::BASE * 2u64 + |d|::PAD] = [3u8, 6u8, 9u8, 12u8, 15u8];

data QBox {
    slots: [u64; (|d|::BASE + |d|::PAD) * 2u64];
}

machine main() -> u8 {
    let q: QBox = QBox { slots: [1u64, 2u64, 3u64, 4u64, 5u64, 6u64] };
    match QTABLE[4] == 15u8 && q.slots[5] == 6u64 {
        true -> 42u8,
        false -> 1u8
    }
}
"""
    qual_packet = encode(
        [("defs", 0), ("app", 0)],
        [(1, 0, "defs")],
        [(0, qual_defs), (1, qual_main)],
        1, b"main",
        paths=["defs.omg", "main.omg"],
    )[0]

    neg_cases = [
        neg_case(
            "array-len-sub-underflow-refused",
            b"""data Bad { a: [u8; 2 - 5]; }
machine main() -> u8 { 42u8 }
""",
            2,
            b"data Bad",
        ),
        neg_case(
            "array-len-div-by-zero-refused",
            b"""data Bad { a: [u8; 8 / 0]; }
machine main() -> u8 { 42u8 }
""",
            2,
            b"data Bad",
        ),
        neg_case(
            "array-len-mul-overflow-refused",
            b"""data Bad { a: [u8; 100000 * 100000]; }
machine main() -> u8 { 42u8 }
""",
            2,
            b"data Bad",
        ),
        neg_case(
            "array-len-signed-const-refused",
            b"""const S: i32 = 4i32;
data Bad { a: [u8; S + 1]; }
machine main() -> u8 { 42u8 }
""",
            2,
            b"data Bad",
        ),
        neg_case(
            "array-len-signed-suffix-refused",
            b"""data Bad { a: [u8; 4i64 + 1]; }
machine main() -> u8 { 42u8 }
""",
            2,
            b"4i64",
        ),
        neg_case(
            "array-len-unbalanced-paren-refused",
            b"""data Bad { a: [u8; (4 + 2]; }
machine main() -> u8 { 42u8 }
""",
            2,
            b"]",
        ),
        neg_case(
            "array-len-unknown-const-refused",
            b"""data Bad { a: [u8; MISSING * 2]; }
machine main() -> u8 { 42u8 }
""",
            2,
            b"data Bad",
        ),
        neg_case(
            "subword-u16-varsum-entry-violated-call-refused",
            b"""machine main() -> u8 { 42u8 }
machine need(a: u16, b: u16, cap: u16) -> u16
    requires a <= cap && b <= cap && a + b <= cap
{
    a + b
}
machine bad(cap: u16) -> u16
    requires cap >= 100u16
{
    need(80u16, 40u16, cap)
}
""",
            2,
            b"need(80u16, 40u16, cap)",
        ),
        neg_case(
            "subword-u8-varsum-entry-violated-call-refused",
            b"""machine main() -> u8 { 42u8 }
machine need(a: u8, b: u8, cap: u8) -> u8
    requires a <= cap && b <= cap && a + b <= cap
{
    a + b
}
machine bad(cap: u8) -> u8
    requires cap >= 50u8
{
    need(30u8, 25u8, cap)
}
""",
            2,
            b"need(30u8, 25u8, cap)",
        ),
    ]

    return (
        [
            ("const-expr-array-lengths-and-subword-varsum",
             application_packet(pos_src.decode()), 42),
            ("const-expr-qualified-array-length", qual_packet, 42),
        ],
        neg_cases,
    )


def call_param_lower_and_const_expr_requires_cases():
    """PR #115: prove call-result lower bounds from result_param_lower in
    prove_bound and prove_word_floor, and fold constant unsigned binary
    expressions (+, -, *) in entry contracts including slice-length equalities."""

    def neg_case(name, src, code, needle):
        wire, _, _, rows = encode(
            [("app", 1)], [], [(0, src)], 0, b"main", paths=["main.omg"]
        )
        off = rows[0][1] + src.index(needle)
        return (name, wire, (code, off))

    pos_src = b"""const MAX_TYPES: u64 = 64u64;
const BASE: u64 = 8u64;
const EXTRA: u64 = 3u64;
const HIGH_FLOOR: u64 = 18446744070709551615u64;
const MAX_U64: u64 = 18446744073709551615u64;
const CAP: u64 = 3000000000u64;

machine sat_add_u64(a: u64, b: u64) -> u64
    ensures result >= a
{
    match b > MAX_U64 - a {
        true -> MAX_U64,
        false -> a + b
    }
}

machine strict_inc_u64(a: u64) -> u64
    requires a < MAX_U64
    ensures result > a
{
    a + 1u64
}

machine need_pos(v: u64) -> u64
    requires v >= 1u64
{
    v - 1u64
}

machine need_cap(d: u64) -> u64
    requires d <= CAP
{
    d
}

machine step_pos(x: u64) -> u64
    requires x >= 1u64
{
    need_pos(sat_add_u64(x, 1u64))
}

machine step_strict(x: u64) -> u64
    requires x < MAX_U64
{
    need_pos(strict_inc_u64(x))
}

machine high_diff(x: u64) -> u64 {
    match x >= HIGH_FLOOR {
        true -> {
            let y: u64 = sat_add_u64(x, 1u64);
            need_cap(MAX_U64 - y)
        },
        false -> 0u64
    }
}

machine check_slice_rhs(buf: @[u8], idx: u64) -> u8
    requires buf.length == MAX_TYPES + 1u64
    requires idx <= MAX_TYPES
{
    buf[idx]
}

machine check_slice_lhs(buf: @[u8], idx: u64) -> u8
    requires MAX_TYPES + 1u64 == buf.length
    requires idx <= MAX_TYPES
{
    buf[idx]
}

machine check_scalar_expr(v: u64, cap: u64) -> u64
    requires v == BASE * EXTRA - 4u64
    requires cap <= BASE + EXTRA
{
    v + cap
}

machine main() -> u8 {
    let a: u64 = step_pos(5u64);
    let b: u64 = step_strict(0u64);
    let d: u64 = high_diff(HIGH_FLOOR);
    mutable buf: [u8; 65];
    buf[64] = 9u8;
    let s1: u8 = check_slice_rhs(@buf[..], 64u64);
    let s2: u8 = check_slice_lhs(@buf[..], 64u64);
    let sc: u64 = check_scalar_expr(20u64, 11u64);
    match a == 5u64 && b == 0u64 && d == 2999999999u64 && s1 == 9u8 && s2 == 9u8 && sc == 31u64 {
        true -> 42u8,
        false -> 1u8
    }
}
"""

    neg_cases = [
        neg_case(
            "call-param-lower-unguarded-arg-refused",
            b"""const MAX_U64: u64 = 18446744073709551615u64;
machine main() -> u8 { 42u8 }
machine sat_add_u64(a: u64, b: u64) -> u64
    ensures result >= a
{
    match b > MAX_U64 - a { true -> MAX_U64, false -> a + b }
}
machine need_pos(v: u64) -> u64
    requires v >= 1u64
{ v - 1u64 }
machine bad(x: u64) -> u64 {
    need_pos(sat_add_u64(x, 1u64))
}
""",
            2,
            b"need_pos(sat_add_u64",
        ),
        neg_case(
            "call-param-lower-insufficient-floor-refused",
            b"""const MAX_U64: u64 = 18446744073709551615u64;
machine main() -> u8 { 42u8 }
machine sat_add_u64(a: u64, b: u64) -> u64
    ensures result >= a
{
    match b > MAX_U64 - a { true -> MAX_U64, false -> a + b }
}
machine need_two(v: u64) -> u64
    requires v >= 2u64
{ v - 2u64 }
machine bad(x: u64) -> u64
    requires x >= 1u64
{
    need_two(sat_add_u64(x, 1u64))
}
""",
            2,
            b"need_two(sat_add_u64",
        ),
        neg_case(
            "call-param-lower-wide-floor-too-low-refused",
            b"""const LOW_FLOOR: u64 = 18446744070709551614u64;
const MAX_U64: u64 = 18446744073709551615u64;
const CAP: u64 = 3000000000u64;
machine main() -> u8 { 42u8 }
machine sat_add_u64(a: u64, b: u64) -> u64
    ensures result >= a
{
    match b > MAX_U64 - a { true -> MAX_U64, false -> a + b }
}
machine need_cap(d: u64) -> u64
    requires d <= CAP
{ d }
machine bad(x: u64) -> u64 {
    match x >= LOW_FLOOR {
        true -> {
            let y: u64 = sat_add_u64(x, 1u64);
            need_cap(MAX_U64 - y)
        },
        false -> 0u64
    }
}
""",
            2,
            b"need_cap(MAX_U64 - y)",
        ),
        neg_case(
            "const-expr-slice-len-rhs-mismatch-refused",
            b"""const MAX_TYPES: u64 = 64u64;
machine check_slice(buf: @[u8]) -> u8
    requires buf.length == MAX_TYPES + 1u64
{ buf[64] }
machine main() -> u8 {
    mutable buf: [u8; 64];
    check_slice(@buf[..])
}
""",
            2,
            b"check_slice(@buf[..])",
        ),
        neg_case(
            "const-expr-slice-len-lhs-mismatch-refused",
            b"""const MAX_TYPES: u64 = 64u64;
machine check_slice(buf: @[u8]) -> u8
    requires MAX_TYPES + 1u64 == buf.length
{ buf[64] }
machine main() -> u8 {
    mutable buf: [u8; 64];
    check_slice(@buf[..])
}
""",
            2,
            b"check_slice(@buf[..])",
        ),
        neg_case(
            "const-expr-scalar-eq-mismatch-refused",
            b"""const BASE: u64 = 8u64;
const EXTRA: u64 = 3u64;
machine check_val(v: u64) -> u64
    requires v == BASE * EXTRA - 4u64
{ v }
machine main() -> u8 {
    let _r: u64 = check_val(19u64);
    42u8
}
""",
            2,
            b"check_val(19u64)",
        ),
        neg_case(
            "const-expr-requires-overflow-refused",
            b"""const MAX_U64: u64 = 18446744073709551615u64;
machine main() -> u8 { 42u8 }
machine bad(x: u64) -> u64
    requires x <= MAX_U64 + 1u64
{ x }
""",
            2,
            b"<= MAX_U64 + 1u64",
        ),
        neg_case(
            "const-expr-requires-underflow-refused",
            b"""const ONE: u64 = 1u64;
machine main() -> u8 { 42u8 }
machine bad(x: u64) -> u64
    requires x <= ONE - 2u64
{ x }
""",
            2,
            b"machine bad(x: u64)",
        ),
    ]

    return (
        [
            ("call-param-lower-and-const-expr-requires",
             encode([("app", 1)], [], [(0, pos_src)], 0, b"main", paths=["main.omg"])[0], 42),
        ],
        neg_cases,
    )


def chained_sum_containment_upper_diff_and_joined_bool_cases():
    from compiler_cases import application_packet

    def neg_case(name, src, code, marker):
        pkt = application_packet(src.decode())
        return (name, pkt, (code, 7 + src.index(marker)))

    pos_src = rb"""
machine copy_lit(dst: @mutable [u8], base: u64, src: @[u8], i: u64) -> u64
    requires i <= src.length && base <= dst.length && src.length <= dst.length - base
    terminates by src.length - i
{
    transition i < src.length {
        true -> {
            dst[base + i] = src[i];
            copy_lit(dst, base, src, i + 1u64)
        },
        _ -> base + i
    }
}

machine zero_pad(dst: @mutable [u8], pos: u64, end: u64) -> u64
    requires pos <= end && end <= dst.length
    terminates by end - pos
{
    transition pos < end {
        true -> {
            dst[pos] = 0u8;
            zero_pad(dst, pos + 1u64, end)
        },
        _ -> pos
    }
}

machine write_framed(lit: @[u8], out: @mutable [u8], wide: bool) -> u64 {
    transition lit.length <= 1024u64 {
        true -> {
            let payload_len: u64 = lit.length + 1u64;
            let data_offset: u64 = match wide { true -> 6u64, _ -> 4u64 };
            let data_end: u64 = data_offset + payload_len;
            let pad: u64 = match data_end & 3u64 {
                0u64 -> 0u64,
                1u64 -> 3u64,
                2u64 -> 2u64,
                _ -> 1u64
            };
            let after_data: u64 = data_end + pad;
            transition out.length >= after_data {
                true -> {
                    let _c: u64 = copy_lit(out, data_offset, lit, 0u64);
                    out[data_offset + lit.length] = 10u8;
                    let idx: u64 = data_offset + lit.length;
                    let nl: u8 = out[idx];
                    let _z: u64 = zero_pad(out, data_end, after_data);
                    match nl == 10u8 { true -> after_data, false -> 0u64 }
                },
                _ -> 0u64
            }
        },
        _ -> 0u64
    }
}

machine write_transitive_sum(lit: @[u8], out: @mutable [u8], limit: u64) -> u64 {
    transition lit.length <= 1024u64 {
        true -> {
            let payload_len: u64 = lit.length + 1u64;
            let data_end: u64 = 2u64 + payload_len;
            transition data_end <= limit && limit <= out.length {
                true -> {
                    let _c: u64 = copy_lit(out, 2u64, lit, 0u64);
                    out[2u64 + lit.length] = 7u8;
                    data_end
                },
                _ -> 0u64
            }
        },
        _ -> 0u64
    }
}

machine scan_triple(s: @[u8], idx: u64) -> bool
    requires idx <= s.length
    terminates by s.length - idx
{
    transition s.length >= 3u64 && idx <= s.length - 3u64 {
        true -> {
            match s[idx] == 58u8 && s[idx + 1u64] == 47u8 && s[idx + 2u64] == 47u8 {
                true -> true,
                false -> scan_triple(s, idx + 1u64)
            }
        },
        false -> false
    }
}

machine scan_scalar_lim(lim: u64, idx: u64) -> u64
    requires idx <= lim
    terminates by lim - idx
{
    transition lim >= 2u64 && idx <= lim - 2u64 {
        true -> scan_scalar_lim(lim, idx + 1u64),
        false -> idx
    }
}

machine dense_lookup(ids: @[u32], id: u32) -> u64 {
    let dense_hit: bool = match id > 0u32 {
        true -> {
            let probe: u64 = (id - 1u32) as u64;
            match probe < ids.length {
                true -> ids[probe] == id,
                false -> false
            }
        },
        false -> false
    };
    match dense_hit {
        true -> (id - 1u32) as u64,
        false -> 99u64
    }
}

machine flipped_joined_bool(id: u32) -> u32 {
    let is_zero: bool = match id == 0u32 {
        true -> true,
        false -> {
            let prev: u32 = id - 1u32;
            prev == 99u32
        }
    };
    match is_zero {
        false -> id - 1u32,
        true -> 0u32
    }
}

machine main() -> u8 {
    let lit: [u8; 3] = [65u8, 66u8, 67u8];
    mutable out: [u8; 16] = [0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8];
    let n1: u64 = write_framed(@lit[..], @mutable out[..], false);
    let n2: u64 = write_transitive_sum(@lit[..], @mutable out[..], 12u64);
    let url: [u8; 6] = [104u8, 58u8, 47u8, 47u8, 97u8, 98u8];
    let ok_scan: bool = scan_triple(@url[..], 0u64);
    let lim_end: u64 = scan_scalar_lim(5u64, 0u64);
    let ids: [u32; 3] = [1u32, 2u32, 3u32];
    let hit: u64 = dense_lookup(@ids[..], 3u32);
    let flip: u32 = flipped_joined_bool(7u32);
    match n1 == 8u64 && n2 == 6u64 && ok_scan && lim_end == 4u64 && hit == 2u64 && flip == 6u32 {
        true -> 42u8,
        false -> 1u8
    }
}
"""

    neg_cases = [
        neg_case(
            "chained-sum-non-strict-index-refused",
            b"""machine main() -> u8 { 42u8 }
machine bad(lit: @[u8], out: @mutable [u8]) -> u8 {
    transition lit.length <= 100u64 {
        true -> {
            let payload_len: u64 = lit.length + 0u64;
            let data_end: u64 = 4u64 + payload_len;
            transition out.length >= data_end {
                true -> { out[4u64 + lit.length] = 10u8; 1u8 },
                _ -> 0u8
            }
        },
        _ -> 0u8
    }
}
""",
            2,
            b"out[4u64 + lit.length]",
        ),
        neg_case(
            "chained-sum-mutated-base-refused",
            b"""machine main() -> u8 { 42u8 }
machine bad(lit: @[u8], out: @mutable [u8]) -> u8 {
    transition lit.length <= 100u64 {
        true -> {
            mutable base: u64 = 4u64;
            let payload_len: u64 = lit.length + 1u64;
            transition base <= 100u64 {
                true -> {
                    let data_end: u64 = base + payload_len;
                    base = 50u64;
                    transition base <= 100u64 && out.length >= data_end {
                        true -> { out[base + lit.length] = 10u8; 1u8 },
                        _ -> 0u8
                    }
                },
                _ -> 0u8
            }
        },
        _ -> 0u8
    }
}
""",
            2,
            b"out[base + lit.length]",
        ),
        neg_case(
            "chained-sum-slice-term-off-by-one-refused",
            b"""machine main() -> u8 { 42u8 }
machine need_copy(dst: @mutable [u8], base: u64, src: @[u8]) -> u64
    requires base <= dst.length && src.length <= dst.length - base
{
    base
}
machine bad(lit: @[u8], out: @mutable [u8]) -> u64 {
    transition lit.length <= 100u64 {
        true -> {
            let data_end: u64 = 4u64 + lit.length;
            transition out.length >= data_end && out.length >= 5u64 {
                true -> need_copy(out, 5u64, lit),
                _ -> 0u64
            }
        },
        _ -> 0u64
    }
}
""",
            2,
            b"need_copy(out, 5u64, lit)",
        ),
        neg_case(
            "chained-sum-wrong-slice-refused",
            b"""machine main() -> u8 { 42u8 }
machine bad(lit: @[u8], other: @[u8], out: @mutable [u8]) -> u8 {
    transition lit.length <= 100u64 {
        true -> {
            let payload_len: u64 = lit.length + 1u64;
            let data_end: u64 = 4u64 + payload_len;
            transition other.length >= data_end {
                true -> { out[4u64 + lit.length] = 10u8; 1u8 },
                _ -> 0u8
            }
        },
        _ -> 0u8
    }
}
""",
            2,
            b"out[4u64 + lit.length]",
        ),
        neg_case(
            "upper-diff-zero-subtrahend-rank-refused",
            b"""machine main() -> u8 { 42u8 }
machine bad(s: @[u8], idx: u64) -> bool
    requires s.length <= 1000u64 && idx <= s.length
    terminates by s.length - idx
{
    transition idx <= s.length - 0u64 {
        true -> bad(s, idx + 1u64),
        false -> false
    }
}
""",
            2,
            b"bad(s, idx + 1u64)",
        ),
        neg_case(
            "upper-diff-unproven-subtrahend-rank-refused",
            b"""machine main() -> u8 { 42u8 }
machine bad(s: @[u8], k: u64, idx: u64) -> bool
    requires s.length <= 1000u64 && idx <= s.length && k <= s.length
    terminates by s.length - idx
{
    transition idx <= s.length - k {
        true -> bad(s, k, idx + 1u64),
        false -> false
    }
}
""",
            2,
            b"bad(s, k, idx + 1u64)",
        ),
        neg_case(
            "upper-diff-mutated-limit-snapshot-refused",
            b"""machine main() -> u8 { 42u8 }
machine need_lt(a: u64, b: u64) -> u64 requires a < b { b - a }
machine bad(idx: u64, lim0: u64) -> u64 {
    mutable lim: u64 = lim0;
    transition lim >= 2u64 {
        true -> {
            let cap: u64 = lim - 2u64;
            lim = 0u64;
            transition idx <= cap {
                true -> need_lt(idx, lim),
                false -> 0u64
            }
        },
        false -> 0u64
    }
}
""",
            2,
            b"need_lt(idx, lim)",
        ),
        neg_case(
            "joined-bool-live-false-arm-refused",
            b"""machine main() -> u8 { 42u8 }
machine bad(ids: @[u32], id: u32) -> u32 {
    let hit: bool = match id > 0u32 {
        true -> {
            let p: u64 = (id - 1u32) as u64;
            p < ids.length
        },
        false -> true
    };
    match hit {
        true -> id - 1u32,
        false -> 0u32
    }
}
""",
            2,
            b"- 1u32,\n        false -> 0u32",
        ),
        neg_case(
            "joined-bool-wrong-polarity-refused",
            b"""machine main() -> u8 { 42u8 }
machine bad(ids: @[u32], id: u32) -> u32 {
    let hit: bool = match id > 0u32 {
        true -> {
            let p: u64 = (id - 1u32) as u64;
            p < ids.length
        },
        false -> false
    };
    match hit {
        false -> id - 1u32,
        true -> 0u32
    }
}
""",
            2,
            b"- 1u32,\n        true -> 0u32",
        ),
        neg_case(
            "joined-bool-mutated-cond-var-refused",
            b"""machine main() -> u8 { 42u8 }
machine bad(id: u32) -> u32 {
    mutable k: u32 = id;
    let hit: bool = match k > 0u32 {
        true -> {
            k = 0u32;
            true
        },
        false -> false
    };
    match hit {
        true -> k - 1u32,
        false -> 0u32
    }
}
""",
            2,
            b"- 1u32,\n        false -> 0u32",
        ),
    ]

    return (
        [
            ("chained-sum-containment-upper-diff-and-joined-bool",
             application_packet(pos_src.decode()), 42),
        ],
        neg_cases,
    )




def predicate_fallthrough_and_immutable_array_guard_cases():
    """PR #116: preserve pure volatile fallthrough facts across subjectless
    transition arms (expiring them on writes, calls, impure predicates, and
    impure non-block targets) and recognize immutable IndexedRead in
    stable_predicate."""

    def neg_case(name, src, code, needle):
        wire, _, _, rows = encode(
            [("app", 1)], [], [(0, src)], 0, b"main", paths=["main.omg"]
        )
        off = rows[0][1] + src.index(needle)
        return (name, wire, (code, off))

    pos_src = b"""data Prop {
    cases_left: [u8; 8];
}

machine touch(x: u8) -> u8 { x }

machine dec_mut_block(p: @mutable Prop, i: u64) -> u8
    requires i < 8u64
{
    transition {
        p.cases_left[i] == 0u8 -> 0u8,
        _ -> {
            let rem: u8 = p.cases_left[i] - 1u8;
            p.cases_left[i] = rem;
            rem
        }
    }
}

machine dec_mut_pure_chain(p: @mutable Prop, i: u64) -> u8
    requires i < 8u64
{
    transition {
        p.cases_left[i] == 0u8 -> 0u8,
        p.cases_left[i] == 1u8 -> 10u8,
        _ -> p.cases_left[i] - 1u8
    }
}

machine dec_imm_after_call(p: @Prop, i: u64) -> u8
    requires i < 8u64
{
    transition {
        p.cases_left[i] == 0u8 -> 0u8,
        _ -> {
            let _t: u8 = touch(1u8);
            p.cases_left[i] - 1u8
        }
    }
}

machine dec_imm_local_after_call(i: u64) -> u8
    requires i < 4u64
{
    let arr: [u8; 4] = [0u8, 5u8, 6u8, 7u8];
    transition {
        arr[i] == 0u8 -> 0u8,
        _ -> {
            let _t: u8 = touch(2u8);
            arr[i] - 1u8
        }
    }
}

machine main() -> u8 {
    mutable p: Prop = Prop { cases_left: [0u8, 3u8, 2u8, 0u8, 0u8, 0u8, 0u8, 0u8] };
    let r1: u8 = dec_mut_block(@mutable p, 1u64);
    let r2: u8 = dec_mut_pure_chain(@mutable p, 1u64);
    let r3: u8 = dec_imm_after_call(@p, 2u64);
    let r4: u8 = dec_imm_local_after_call(1u64);
    match r1 == 2u8 && r2 == 1u8 && r3 == 1u8 && r4 == 4u8 {
        true -> 42u8,
        false -> 1u8
    }
}
"""

    neg_cases = [
        neg_case(
            "fallthrough-mut-write-expires-refused",
            b"""data Prop { cases_left: [u8; 8]; }
machine main() -> u8 { 42u8 }
machine bad(p: @mutable Prop, i: u64) -> u8
    requires i < 8u64
{
    transition {
        p.cases_left[i] == 0u8 -> 0u8,
        _ -> {
            p.cases_left[i] = 0u8;
            p.cases_left[i] - 1u8
        }
    }
}
""",
            2,
            b"- 1u8",
        ),
        neg_case(
            "fallthrough-mut-call-expires-refused",
            b"""data Prop { cases_left: [u8; 8]; }
machine main() -> u8 { 42u8 }
machine clear_slot(p: @mutable Prop, i: u64)
    requires i < 8u64
{
    p.cases_left[i] = 0u8;
}
machine bad(p: @mutable Prop, i: u64) -> u8
    requires i < 8u64
{
    transition {
        p.cases_left[i] == 0u8 -> 0u8,
        _ -> {
            clear_slot(p, i);
            p.cases_left[i] - 1u8
        }
    }
}
""",
            2,
            b"- 1u8",
        ),
        neg_case(
            "fallthrough-impure-predicate-expires-refused",
            b"""data Prop { cases_left: [u8; 8]; }
machine main() -> u8 { 42u8 }
machine clear_and_false(p: @mutable Prop, i: u64) -> bool
    requires i < 8u64
{
    p.cases_left[i] = 0u8;
    false
}
machine bad(p: @mutable Prop, i: u64) -> u8
    requires i < 8u64
{
    transition {
        p.cases_left[i] == 0u8 -> 0u8,
        clear_and_false(p, i) -> 1u8,
        _ -> p.cases_left[i] - 1u8
    }
}
""",
            2,
            b"- 1u8",
        ),
        neg_case(
            "fallthrough-impure-target-expires-refused",
            b"""data Prop { cases_left: [u8; 8]; }
machine main() -> u8 { 42u8 }
machine zero_and_ret(p: @mutable Prop, i: u64) -> u8
    requires i < 8u64
{
    p.cases_left[i] = 0u8;
    0u8
}
machine bad(p: @mutable Prop, i: u64) -> u8
    requires i < 8u64
{
    transition {
        p.cases_left[i] == 0u8 -> 0u8,
        _ -> zero_and_ret(p, i) + (p.cases_left[i] - 1u8)
    }
}
""",
            2,
            b"- 1u8",
        ),
        neg_case(
            "fallthrough-volatile-under-stable-guard-expires-on-write-refused",
            b"""data Prop { cases_left: [u8; 8]; }
machine main() -> u8 { 42u8 }
machine bad(p: @mutable Prop, i: u64, flag: u64) -> u8
    requires i < 8u64
{
    transition {
        p.cases_left[i] == 0u8 -> 0u8,
        flag > 0u64 -> {
            p.cases_left[i] = 0u8;
            p.cases_left[i] - 1u8
        },
        _ -> 0u8
    }
}
""",
            2,
            b"- 1u8",
        ),
        neg_case(
            "fallthrough-wrong-zero-guard-refused",
            b"""data Prop { cases_left: [u8; 8]; }
machine main() -> u8 { 42u8 }
machine bad(p: @mutable Prop, i: u64) -> u8
    requires i < 8u64
{
    transition {
        p.cases_left[i] == 2u8 -> 0u8,
        _ -> p.cases_left[i] - 1u8
    }
}
""",
            2,
            b"- 1u8",
        ),
    ]

    return (
        [
            ("predicate-fallthrough-and-immutable-array-guard",
             encode([("app", 1)], [], [(0, pos_src)], 0, b"main", paths=["main.omg"])[0], 42),
        ],
        neg_cases,
    )


def wide_signed_requires_and_mul_cases():
    def neg_case(name, src, status, needle):
        wire, _, _, rows = encode(
            [("app", 1)], [], [(0, src)], 0, b"main", paths=["main.omg"]
        )
        off = rows[0][1] + src.index(needle)
        return (name, wire, (status, off))

    pos_src = rb"""
machine need_wide_window(cmin: i64, cmax: i64) -> i64
    requires cmin >= -2147483648i64 && cmin <= 4294967295i64 && cmax >= -2147483648i64 && cmax <= 4294967295i64
{
    cmax - cmin
}

machine transitive_wide_caller(cmin: i64, cmax: i64) -> i64 {
    match cmin > cmax || cmin < -2147483648i64 || cmax > 4294967295i64 {
        true -> 0i64,
        _ -> need_wide_window(cmin, cmax)
    }
}

machine pow2_loop(k: u64, acc: i64) -> i64
    requires k <= 62u64 && acc >= 1i64 && acc <= 4611686018427387904i64
    terminates by k
{
    transition k == 0u64 {
        true -> acc,
        false -> {
            transition acc <= 2305843009213693952i64 {
                true -> pow2_loop(k - 1u64, acc * 2i64),
                false -> acc
            }
        }
    }
}

machine asym_mul(mapped: i64, scale: i64) -> i64 {
    match mapped < -2147483648i64 || mapped > 4294967295i64 || scale < -2147483647i64 || scale > 2147483647i64 {
        true -> 0i64,
        _ -> mapped * scale
    }
}

machine shl_floor_div(mapped: i64, shift: i64) -> i64
    requires mapped >= -1000000000000i64 && mapped <= 1000000000000i64
{
    match shift < 0i64 || shift >= 32i64 {
        true -> 0i64,
        _ -> {
            let div: i64 = (1u64 << (shift as u32)) as i64;
            match mapped < 0i64 && (mapped % div) != 0i64 {
                true -> (mapped / div) - 1i64,
                _ -> mapped / div
            }
        }
    }
}

machine half_minus_one(v: i64) -> i64 {
    (v / 2i64) - 1i64
}

machine main() -> u8 {
    let a: i64 = transitive_wide_caller(-10i64, 32i64);
    let b: i64 = pow2_loop(5u64, 1i64);
    let c: i64 = asym_mul(21i64, 2i64);
    let d: i64 = shl_floor_div(-5i64, 1i64);
    let e: i64 = half_minus_one(86i64);
    match a == 42i64 && b == 32i64 && c == 42i64 && d == -3i64 && e == 42i64 {
        true -> 42u8,
        _ -> 1u8
    }
}
"""

    neg_cases = [
        neg_case(
            "wide-signed-requires-off-by-one-upper-refused",
            b"""machine need(x: i64) -> i64 requires x <= 4294967295i64 { x }
machine bad(x: i64) -> i64 {
    match x <= 4294967296i64 {
        true -> need(x),
        _ -> 0i64
    }
}
machine main() -> u8 { let _v: i64 = bad(1i64); 0u8 }
""",
            2,
            b"need(x)",
        ),
        neg_case(
            "wide-signed-requires-off-by-one-lower-refused",
            b"""machine need(x: i64) -> i64 requires x >= -2147483648i64 { x }
machine bad(x: i64) -> i64 {
    match x >= -2147483649i64 {
        true -> need(x),
        _ -> 0i64
    }
}
machine main() -> u8 { let _v: i64 = bad(1i64); 0u8 }
""",
            2,
            b"need(x)",
        ),
        neg_case(
            "wide-signed-transitive-wrong-direction-refused",
            b"""machine need(cmin: i64, cmax: i64) -> i64
    requires cmin <= 4294967295i64 && cmax <= 4294967295i64
{ cmax }
machine bad(cmin: i64, cmax: i64) -> i64 {
    match cmin < cmax || cmax > 4294967295i64 {
        true -> 0i64,
        _ -> need(cmin, cmax)
    }
}
machine main() -> u8 { let _v: i64 = bad(2i64, 1i64); 0u8 }
""",
            2,
            b"need(cmin, cmax)",
        ),
        neg_case(
            "wide-signed-mul-two-overflow-refused",
            b"""machine bad(acc: i64) -> i64
    requires acc >= 1i64 && acc <= 4611686018427387904i64
{
    acc * 2i64
}
machine main() -> u8 { let _v: i64 = bad(1i64); 0u8 }
""",
            2,
            b"* 2i64",
        ),
        neg_case(
            "wide-signed-mul-asymmetric-overflow-refused",
            b"""machine bad(mapped: i64, scale: i64) -> i64 {
    match mapped < -2147483648i64 || mapped > 4294967296i64 || scale < -2147483647i64 || scale > 2147483647i64 {
        true -> 0i64,
        _ -> mapped * scale
    }
}
machine main() -> u8 { let _v: i64 = bad(1i64, 2i64); 0u8 }
""",
            2,
            b"* scale",
        ),
        neg_case(
            "wide-signed-shl-zero-base-div-refused",
            b"""machine bad(mapped: i64, shift: i64) -> i64 {
    match shift < 0i64 || shift >= 32i64 {
        true -> 0i64,
        _ -> {
            let div: i64 = (0u64 << (shift as u32)) as i64;
            mapped / div
        }
    }
}
machine main() -> u8 { let _v: i64 = bad(1i64, 1i64); 0u8 }
""",
            2,
            b"/ div",
        ),
        neg_case(
            "wide-signed-div-by-one-sub-one-refused",
            b"""machine bad(v: i64) -> i64 {
    (v / 1i64) - 1i64
}
machine main() -> u8 { let _v: i64 = bad(4i64); 0u8 }
""",
            2,
            b"- 1i64",
        ),
    ]

    return (
        [
            ("wide-signed-requires-and-mul",
             encode([("app", 1)], [], [(0, pos_src)], 0, b"main", paths=["main.omg"])[0], 42),
        ],
        neg_cases,
    )


def radix_split_const_extent_transition_exit_and_indexed_add_cases():
    """Verify conjunction-descending disjunctive guard splitting with != ceiling
    tightening, constant-addend SliceExtent sum ordering, active branch-guard
    forwarding in scalar exit contracts, and stable computed-index IndexedOrder."""

    def neg_case(name, src, code, needle):
        wire, _, _, rows = encode(
            [("app", 1)], [], [(0, src)], 0, b"main", paths=["main.omg"]
        )
        off = rows[0][1] + src.index(needle)
        return (name, wire, (code, off))

    pos_src = b"""machine accum_decimal(acc: u64, byte: u8) -> u64 {
    match byte < 48u8 || byte > 57u8 {
        true -> 0u64,
        false -> {
            let digit: u64 = (byte - 48u8) as u64;
            match acc > 1844674407370955161u64 || (acc == 1844674407370955161u64 && digit > 5u64) {
                true -> 0u64,
                false -> acc * 10u64 + digit
            }
        }
    }
}

machine read_window(input: @[u8], offset: u64, idx: u64) -> u8
    requires offset <= input.length && 64u64 <= input.length - offset
    requires idx <= 64u64
{
    transition idx >= 64u64 {
        true -> 0u8,
        false -> input[offset + idx]
    }
}

machine clamp_u64(x: u64) -> u64
    ensures result <= 16u64
{
    transition x <= 16u64 {
        true -> x,
        false -> 16u64
    }
}

machine clamp_i32(x: i32) -> i32
    ensures result >= -10i32 && result <= 10i32
{
    transition x >= -10i32 && x <= 10i32 {
        true -> x,
        false -> 0i32
    }
}

machine span_width(pos: u64, end: u64, sink: @mutable [u64]) -> u64
    requires pos <= end
{
    let w: u64 = end - pos;
    transition sink.length > 0u64 {
        true -> {
            sink[0u64] = w;
            w
        },
        false -> w
    }
}

machine csr_width(offsets: @[u64], k: u64, sink: @mutable [u64]) -> u64 {
    match {
        offsets.length == 0u64 -> 0u64,
        k >= offsets.length - 1u64 -> 0u64,
        offsets[k] > offsets[k + 1u64] -> 0u64,
        _ -> span_width(offsets[k], offsets[k + 1u64], sink)
    }
}

machine main() -> u8 {
    let v1: u64 = accum_decimal(1844674407370955161u64, 53u8);
    let v2: u64 = accum_decimal(1844674407370955160u64, 57u8);
    let v3: u64 = accum_decimal(1844674407370955161u64, 54u8);
    let buf: @[u8] = "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdefX";
    let b0: u8 = match 1u64 <= buf.length && 64u64 <= buf.length - 1u64 {
        true -> read_window(buf, 1u64, 63u64),
        false -> 0u8
    };
    let cu: u64 = clamp_u64(99u64) + clamp_u64(11u64);
    let cs: i32 = clamp_i32(-5i32) + clamp_i32(40i32);
    let offs: [u64; 3] = [2u64, 9u64, 15u64];
    mutable sink: [u64; 1];
    let w: u64 = csr_width(@offs[0u64..3u64], 1u64, @mutable sink[0u64..1u64]);
    match v1 == 18446744073709551615u64 && v2 == 18446744073709551609u64 &&
          v3 == 0u64 && b0 == 88u8 && cu == 27u64 && cs == -5i32 && w == 6u64 && sink[0u64] == 6u64 {
        true -> 42u8,
        false -> 1u8
    }
}
"""

    neg_cases = [
        neg_case(
            "radix-split-digit-off-by-one-refused",
            b"""machine main() -> u8 { 42u8 }
machine bad(acc: u64, byte: u8) -> u64 {
    match byte < 48u8 || byte > 57u8 {
        true -> 0u64,
        false -> {
            let digit: u64 = (byte - 48u8) as u64;
            match acc > 1844674407370955161u64 || (acc == 1844674407370955161u64 && digit > 6u64) {
                true -> 0u64,
                false -> acc * 10u64 + digit
            }
        }
    }
}
""",
            2,
            b"+ digit",
        ),
        neg_case(
            "radix-split-wrong-neq-threshold-refused",
            b"""machine main() -> u8 { 42u8 }
machine bad(acc: u64, byte: u8) -> u64 {
    match byte < 48u8 || byte > 57u8 {
        true -> 0u64,
        false -> {
            let digit: u64 = (byte - 48u8) as u64;
            match acc > 1844674407370955161u64 || (acc == 1844674407370955160u64 && digit > 5u64) {
                true -> 0u64,
                false -> acc * 10u64 + digit
            }
        }
    }
}
""",
            2,
            b"+ digit",
        ),
        neg_case(
            "radix-split-mutated-acc-refused",
            b"""machine main() -> u8 { 42u8 }
machine bad(acc: u64, byte: u8) -> u64 {
    mutable a: u64 = acc;
    match byte < 48u8 || byte > 57u8 {
        true -> 0u64,
        false -> {
            let digit: u64 = (byte - 48u8) as u64;
            match a > 1844674407370955161u64 || (a == 1844674407370955161u64 && digit > 5u64) {
                true -> 0u64,
                false -> {
                    a = acc;
                    a * 10u64 + digit
                }
            }
        }
    }
}
""",
            2,
            b"* 10u64",
        ),
        neg_case(
            "const-extent-inclusive-index-refused",
            b"""machine main() -> u8 { 42u8 }
machine bad(input: @[u8], offset: u64, idx: u64) -> u8
    requires offset <= input.length && 64u64 <= input.length - offset
    requires idx <= 64u64
{
    input[offset + idx]
}
""",
            2,
            b"input[offset + idx]",
        ),
        neg_case(
            "const-extent-limit-too-small-refused",
            b"""machine main() -> u8 { 42u8 }
machine bad(input: @[u8], offset: u64, idx: u64) -> u8
    requires offset <= input.length && 63u64 <= input.length - offset
    requires idx <= 64u64
{
    transition idx >= 64u64 {
        true -> 0u8,
        false -> input[offset + idx]
    }
}
""",
            2,
            b"input[offset + idx]",
        ),
        neg_case(
            "const-extent-unbounded-other-refused",
            b"""machine main() -> u8 { 42u8 }
machine bad(input: @[u8], offset: u64, other: u64, idx: u64) -> u8
    requires offset <= input.length && 64u64 <= input.length - offset
    requires other <= input.length && idx < 64u64
{
    input[other + idx]
}
""",
            2,
            b"+ idx",
        ),
        neg_case(
            "transition-exit-unsigned-guard-too-loose-refused",
            b"""machine main() -> u8 { 42u8 }
machine bad(x: u64) -> u64
    ensures result <= 16u64
{
    transition x <= 17u64 {
        true -> x,
        false -> 16u64
    }
}
""",
            2,
            b"ensures result <= 16u64",
        ),
        neg_case(
            "transition-exit-signed-guard-too-loose-refused",
            b"""machine main() -> u8 { 42u8 }
machine bad(x: i32) -> i32
    ensures result >= -10i32 && result <= 10i32
{
    transition x >= -10i32 && x <= 11i32 {
        true -> x,
        false -> 0i32
    }
}
""",
            2,
            b"ensures result >= -10i32 && result <= 10i32",
        ),
        neg_case(
            "indexed-add-flipped-order-refused",
            b"""machine main() -> u8 { 42u8 }
machine span_width(pos: u64, end: u64) -> u64
    requires pos <= end
{
    end - pos
}
machine bad(offsets: @[u64], k: u64) -> u64 {
    match {
        offsets.length == 0u64 -> 0u64,
        k >= offsets.length - 1u64 -> 0u64,
        offsets[k] < offsets[k + 1u64] -> 0u64,
        _ -> span_width(offsets[k], offsets[k + 1u64])
    }
}
""",
            2,
            b"span_width(offsets[k]",
        ),
        neg_case(
            "indexed-add-mut-slice-call-refused",
            b"""machine main() -> u8 { 42u8 }
machine span_width(pos: u64, end: u64, sink: @mutable [u64]) -> u64
    requires pos <= end
{
    let w: u64 = end - pos;
    transition sink.length > 0u64 {
        true -> { sink[0u64] = w; w },
        false -> w
    }
}
machine bad(offsets: @mutable [u64], k: u64, sink: @mutable [u64]) -> u64 {
    match {
        offsets.length == 0u64 -> 0u64,
        k >= offsets.length - 1u64 -> 0u64,
        offsets[k] > offsets[k + 1u64] -> 0u64,
        _ -> span_width(offsets[k], offsets[k + 1u64], sink)
    }
}
""",
            2,
            b"span_width(offsets[k]",
        ),
    ]

    return (
        [
            ("radix-split-const-extent-transition-exit-and-indexed-add",
             encode([("app", 1)], [], [(0, pos_src)], 0, b"main", paths=["main.omg"])[0], 42),
        ],
        neg_cases,
    )



def saturating_mul_call_lower_extent_min_bridge_and_sub_slice_rank_cases():
    """Cover unsigned saturating multiplication (`*|`), call result_param_lower
    guard chaining, SliceExtent unsigned minimum floor, small-constant order
    bridging, and shifted-down slice-length difference ranking (`s.length - C - i`)."""
    pos_src = b"""
machine find_delim(input: @[u8], start: u64) -> u64
    requires start <= input.length
    ensures result >= start && result <= input.length
    terminates by input.length - start
{
    transition start < input.length {
        false -> start,
        true ->
            match input[start] == 10u8 {
                true -> start,
                false -> find_delim(input, start + 1u64)
            }
    }
}

machine strict_next(input: @[u8], start: u64) -> u64
    requires start < input.length
    ensures result > start && result <= input.length
{
    start + 1u64
}

machine read_before_delim(input: @[u8], offset: u64) -> u8
    requires offset <= input.length
{
    let nl: u64 = find_delim(input, offset);
    match nl >= input.length {
        true -> 0u8,
        false -> input[offset]
    }
}

machine read_before_strict(input: @[u8], offset: u64) -> u8
    requires offset < input.length
{
    let nxt: u64 = strict_next(input, offset);
    match nxt <= input.length {
        true -> input[offset],
        false -> 0u8
    }
}

machine require_nonempty(n: u64) -> u64
    requires n >= 1u64
{
    n
}

machine init_csr(block_count: u64, offsets: @mutable [u64]) -> u64
    requires block_count + 1u64 <= offsets.length
{
    offsets[0u64] = 7u64;
    require_nonempty(offsets.length)
}

machine init_two(block_count: u64, offsets: @mutable [u64]) -> u64
    requires block_count + 2u64 <= offsets.length
{
    offsets[1u64] = 9u64;
    offsets[1u64]
}

machine accept_count(n: u64, count: u64) -> u64
    requires n <= count
{
    n
}

machine bridge_match_count(count: u64, idx: u64, match_count: u64) -> u64
    requires idx <= count && match_count <= 0u64
{
    transition idx == count {
        true -> match_count,
        false -> accept_count(match_count + 1u64, count)
    }
}

machine check_sorted(blocks: @[u64], i: u64) -> bool
    requires blocks.length > 1u64 && i <= blocks.length - 1u64
    terminates by blocks.length - 1u64 - i
{
    transition i < blocks.length - 1u64 {
        true ->
            match blocks[i] >= blocks[i + 1u64] {
                true -> false,
                false -> check_sorted(blocks, i + 1u64)
            },
        false -> true
    }
}

machine check_sorted_shift2(blocks: @[u64], i: u64) -> bool
    requires i + 2u64 <= blocks.length
    terminates by blocks.length - 2u64 - i
{
    transition i + 2u64 < blocks.length {
        true ->
            match blocks[i] >= blocks[i + 2u64] {
                true -> false,
                false -> check_sorted_shift2(blocks, i + 1u64)
            },
        false -> true
    }
}

machine main() -> u8 {
    let a8: u8 = 16u8 *| 16u8;
    let b8: u8 = 12u8 *| 10u8;
    let c8: u8 = 0u8 *| 255u8;
    let a16: u16 = 256u16 *| 256u16;
    let b16: u16 = 300u16 *| 100u16;
    let a32: u32 = 65536u32 *| 65536u32;
    let b32: u32 = 100000u32 *| 40000u32;
    let c32: u32 = 0u32 *| 4294967295u32;
    let a64: u64 = 4294967296u64 *| 4294967296u64;
    let b64: u64 = 1000000u64 *| 56u64;
    let c64: u64 = 0u64 *| 18446744073709551615u64;
    let d64: u64 = 18446744073709551615u64 *| 1u64;
    let e64: u64 = 18446744073709551615u64 *| 2u64;
    let f64: u64 = 18446744073709551615u64 *| 0u64;
    let mul_ok: bool = a8 == 255u8 && b8 == 120u8 && c8 == 0u8 &&
        a16 == 65535u16 && b16 == 30000u16 &&
        a32 == 4294967295u32 && b32 == 4000000000u32 && c32 == 0u32 &&
        a64 == 18446744073709551615u64 && b64 == 56000000u64 &&
        c64 == 0u64 && d64 == 18446744073709551615u64 &&
        e64 == 18446744073709551615u64 && f64 == 0u64;

    let buf: [u8; 4] = [65u8, 66u8, 10u8, 67u8];
    let ch1: u8 = read_before_delim(buf[0u64..4u64], 1u64);
    let ch2: u8 = read_before_strict(buf[0u64..4u64], 0u64);

    mutable offs: [u64; 3] = [0u64, 0u64, 0u64];
    let len1: u64 = init_csr(2u64, @mutable offs[0u64..3u64]);
    let v2: u64 = init_two(1u64, @mutable offs[0u64..3u64]);

    let br: u64 = bridge_match_count(3u64, 0u64, 0u64);

    let sorted: [u64; 4] = [2u64, 5u64, 9u64, 12u64];
    let unsorted: [u64; 4] = [2u64, 9u64, 5u64, 12u64];
    let s1: bool = check_sorted(sorted[0u64..4u64], 0u64);
    let s2: bool = !check_sorted(unsorted[0u64..4u64], 0u64);
    let s3: bool = check_sorted_shift2(sorted[0u64..4u64], 0u64);

    match mul_ok && ch1 == 66u8 && ch2 == 65u8 && len1 == 3u64 && offs[0u64] == 7u64 &&
        v2 == 9u64 && br == 1u64 && s1 && s2 && s3 {
        true -> 42u8,
        false -> 1u8
    }
}
"""

    def neg_case(name, src, code, needle):
        pkt, _, _, rows = encode([("app", 1)], [], [(0, src)], 0, b"main", paths=["main.omg"])
        return (name, pkt, (code, rows[0][1] + src.index(needle)))

    neg_cases = [
        neg_case(
            "sat-mul-signed-i64-refused",
            b"""
machine main() -> u8 {
    let x: i64 = 3i64 *| 4i64;
    match x > 0i64 { true -> 42u8, false -> 1u8 }
}
""",
            2,
            b"*|",
        ),
        neg_case(
            "sat-mul-mixed-width-refused",
            b"""
machine main() -> u8 {
    let x: u64 = 3u32 *| 4u64;
    match x > 0u64 { true -> 42u8, false -> 1u8 }
}
""",
            1,
            b"*|",
        ),
        neg_case(
            "call-lower-inclusive-bound-index-refused",
            b"""
machine find_delim(input: @[u8], start: u64) -> u64
    requires start <= input.length
    ensures result >= start && result <= input.length
{
    start
}

machine bad(input: @[u8], offset: u64) -> u8
    requires offset <= input.length
{
    let nl: u64 = find_delim(input, offset);
    match nl <= input.length {
        true -> input[offset],
        false -> 0u8
    }
}

machine main() -> u8 {
    let b: [u8; 2] = [1u8, 2u8];
    let _x: u8 = bad(b[0u64..2u64], 0u64);
    42u8
}
""",
            2,
            b"input[offset]",
        ),
        neg_case(
            "call-lower-mutated-offset-refused",
            b"""
machine find_delim(input: @[u8], start: u64) -> u64
    requires start <= input.length
    ensures result >= start && result <= input.length
{
    start
}

machine bad(input: @[u8], init: u64) -> u8
    requires init <= input.length
{
    mutable offset: u64 = init;
    match offset <= input.length {
        false -> 0u8,
        true -> {
            let nl: u64 = find_delim(input, offset);
            offset = input.length;
            match nl < input.length {
                true -> input[offset],
                false -> 0u8
            }
        }
    }
}

machine main() -> u8 {
    let b: [u8; 2] = [1u8, 2u8];
    let _x: u8 = bad(b[0u64..2u64], 0u64);
    42u8
}
""",
            2,
            b"input[offset]",
        ),
        neg_case(
            "slice-extent-zero-const-index-zero-refused",
            b"""
machine bad(block_count: u64, offsets: @mutable [u64])
    requires block_count + 0u64 <= offsets.length
{
    offsets[0u64] = 0u64;
}

machine main() -> u8 {
    mutable a: [u64; 1] = [0u64];
    bad(0u64, @mutable a[0u64..1u64]);
    42u8
}
""",
            2,
            b"offsets[0u64]",
        ),
        neg_case(
            "slice-extent-one-const-index-one-refused",
            b"""
machine bad(block_count: u64, offsets: @mutable [u64])
    requires block_count + 1u64 <= offsets.length
{
    offsets[1u64] = 0u64;
}

machine main() -> u8 {
    mutable a: [u64; 2] = [0u64, 0u64];
    bad(0u64, @mutable a[0u64..2u64]);
    42u8
}
""",
            2,
            b"offsets[1u64]",
        ),
        neg_case(
            "small-bridge-off-by-one-refused",
            b"""
machine accept_count(n: u64, count: u64) -> u64
    requires n <= count
{
    n
}

machine bad(count: u64, idx: u64, match_count: u64) -> u64
    requires idx <= count && match_count <= 1u64
{
    transition idx == count {
        true -> match_count,
        false -> accept_count(match_count + 1u64, count)
    }
}

machine main() -> u8 {
    let _r: u64 = bad(1u64, 0u64, 1u64);
    42u8
}
""",
            2,
            b"accept_count(match_count + 1u64, count)",
        ),
        neg_case(
            "sub-slice-rank-missing-shift-entry-refused",
            b"""
machine bad(blocks: @[u64], i: u64) -> bool
    requires blocks.length > 1u64 && i <= blocks.length
    terminates by blocks.length - 1u64 - i
{
    transition i < blocks.length - 1u64 {
        true -> bad(blocks, i + 1u64),
        false -> true
    }
}

machine main() -> u8 {
    let a: [u64; 3] = [1u64, 2u64, 3u64];
    let _r: bool = bad(a[0u64..3u64], 0u64);
    42u8
}
""",
            1,
            b"machine bad",
        ),
        neg_case(
            "sub-slice-rank-shift2-insufficient-entry-refused",
            b"""
machine bad(blocks: @[u64], i: u64) -> bool
    requires blocks.length >= 2u64 && i + 1u64 <= blocks.length
    terminates by blocks.length - 2u64 - i
{
    transition i + 2u64 < blocks.length {
        true -> bad(blocks, i + 1u64),
        false -> true
    }
}

machine main() -> u8 {
    let a: [u64; 3] = [1u64, 2u64, 3u64];
    let _r: bool = bad(a[0u64..3u64], 0u64);
    42u8
}
""",
            1,
            b"machine bad",
        ),
        neg_case(
            "sub-slice-rank-non-increasing-self-call-refused",
            b"""
machine bad(blocks: @[u64], i: u64) -> bool
    requires blocks.length > 1u64 && i <= blocks.length - 1u64
    terminates by blocks.length - 1u64 - i
{
    transition i < blocks.length - 1u64 {
        true -> bad(blocks, i),
        false -> true
    }
}

machine main() -> u8 {
    let a: [u64; 3] = [1u64, 2u64, 3u64];
    let _r: bool = bad(a[0u64..3u64], 0u64);
    42u8
}
""",
            2,
            b"bad(blocks, i)",
        ),
        neg_case(
            "slice-term-headroom-inclusive-guard-refused",
            b"""
machine bad(blocks: @[u64], i: u64) -> bool
    requires blocks.length > 1u64 && i <= blocks.length - 1u64
    terminates by blocks.length - 1u64 - i
{
    transition i <= blocks.length - 1u64 {
        true -> bad(blocks, i + 1u64),
        false -> true
    }
}

machine main() -> u8 {
    let a: [u64; 3] = [1u64, 2u64, 3u64];
    let _r: bool = bad(a[0u64..3u64], 0u64);
    42u8
}
""",
            2,
            b"bad(blocks, i + 1u64)",
        ),
        neg_case(
            "slice-term-headroom-step-two-refused",
            b"""
machine bad(blocks: @[u64], i: u64) -> bool
    requires i + 2u64 <= blocks.length
    terminates by blocks.length - 2u64 - i
{
    transition i + 2u64 < blocks.length {
        true -> bad(blocks, i + 2u64),
        false -> true
    }
}

machine main() -> u8 {
    let a: [u64; 4] = [1u64, 2u64, 3u64, 4u64];
    let _r: bool = bad(a[0u64..4u64], 0u64);
    42u8
}
""",
            2,
            b"bad(blocks, i + 2u64)",
        ),
    ]

    return (
        [
            ("saturating-mul-call-lower-extent-min-bridge-and-sub-slice-rank",
             encode([("app", 1)], [], [(0, pos_src)], 0, b"main", paths=["main.omg"])[0], 42),
        ],
        neg_cases,
    )


def subrange_oob_call_param_slice_diff_lit_eq_extent_and_sum_rank_cases():
    """Cover omitted-start/end subrange SliceExtent calls, call result_param_upper
    chaining in transitive_guard_ordered, literal-subject guard_sum_at_length,
    slice-length equality SliceExtent (`offsets.length == count + 1u64`), and
    unweighted two-parameter sum ranking (`terminates by a + b` and `n + n`)."""
    pos_src = b"""
machine sub_span(p: @[u64], start: u64, span: u64) -> u64
    requires start <= p.length && span <= p.length - start
    ensures result <= p.length
{
    start + span
}

machine call_omitted_subranges(p: @mutable [u64], count: u64) -> u64
    requires count <= p.length
{
    let a: u64 = sub_span(@p[..count], 0u64, count);
    let b: u64 = sub_span(@p[..], 0u64, count);
    match a < 100u64 && b < 100u64 {
        true -> a + b,
        false -> 0u64
    }
}

machine upper_bound(entries: @[u64], lo: u64, hi: u64) -> u64
    requires lo <= hi && hi <= entries.length
    ensures result >= lo && result <= hi
{
    hi
}

machine take_lt(x: u64, lim: u64) -> u64
    requires x < lim
{
    x
}

machine chain_call_param_upper(entries: @[u64], start: u64, limit: u64) -> u64
    requires start < entries.length && limit <= entries.length && start <= limit
{
    let end_len: u64 = upper_bound(entries, start, entries.length);
    let mid_pos: u64 = upper_bound(entries, start, end_len);
    let chosen: u64 = match mid_pos < end_len {
        true -> mid_pos,
        false -> start
    };
    let end_lim: u64 = upper_bound(entries, start, limit);
    let v1: u64 = entries[chosen];
    let v2: u64 = match start < end_lim {
        true -> take_lt(start, limit),
        false -> 0u64
    };
    match v1 < 100u64 && v2 < 100u64 {
        true -> v1 + v2,
        false -> 0u64
    }
}

machine read_after_digest(input: @[u8], offset: u64) -> u8
    requires offset <= 1000u64
{
    match offset <= input.length && 65u64 <= input.length - offset {
        false -> 0u8,
        true -> input[offset + 64u64]
    }
}

machine read_after_digest_strict(input: @[u8], offset: u64) -> u8
    requires offset <= 1000u64
{
    match offset <= input.length && 64u64 < input.length - offset {
        false -> 0u8,
        true -> input[offset + 64u64]
    }
}

machine check_csr(block_count: u64, offsets: @[u64], i: u64) -> bool
    requires block_count <= 64u64 && offsets.length == block_count + 1u64 && i <= block_count
    terminates by block_count - i
{
    transition i < block_count {
        true ->
            match offsets[i] > offsets[i + 1u64] {
                true -> false,
                false -> check_csr(block_count, offsets, i + 1u64)
            },
        false -> true
    }
}

machine check_csr_sym(block_count: u64, offsets: @[u64], i: u64) -> bool
    requires block_count <= 64u64 && block_count + 1u64 == offsets.length && i <= block_count
    terminates by block_count - i
{
    transition i < block_count {
        true ->
            match offsets[i] > offsets[i + 1u64] {
                true -> false,
                false -> check_csr_sym(block_count, offsets, i + 1u64)
            },
        false -> true
    }
}

machine run_csr(block_count: u64, offsets: @[u64]) -> bool {
    match block_count <= 64u64 && offsets.length == block_count + 1u64 {
        true -> check_csr(block_count, offsets, 0u64) && check_csr_sym(block_count, offsets, 0u64),
        false -> false
    }
}

machine intersect_sum(a: u64, b: u64, immediate: @[u64], limit: u64) -> u64
    requires limit <= 65u64 && limit <= immediate.length && a < limit && b < limit
    terminates by a + b
{
    transition a != b {
        true ->
            match a > b {
                true -> {
                    let next_a: u64 = immediate[a];
                    match next_a < a && next_a < limit {
                        true -> intersect_sum(next_a, b, immediate, limit),
                        false -> 0u64
                    }
                },
                false -> {
                    let next_b: u64 = immediate[b];
                    match next_b < b && next_b < limit {
                        true -> intersect_sum(a, next_b, immediate, limit),
                        false -> 0u64
                    }
                }
            },
        false -> a
    }
}

machine double_rank(n: u64, acc: u64) -> u64
    requires n <= 16u64 && acc <= 100u64
    terminates by n + n
{
    transition n > 0u64 && acc < 100u64 {
        true -> double_rank(n - 1u64, acc + 1u64),
        false -> acc
    }
}

machine main() -> u8 {
    mutable arr: [u64; 4] = [10u64, 20u64, 30u64, 40u64];
    let r1: u64 = call_omitted_subranges(@mutable arr[0u64..4u64], 3u64);
    let r2: u64 = chain_call_param_upper(arr[0u64..4u64], 1u64, 3u64);

    let buf: [u8; 70] = [
        0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,
        0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,
        0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,
        0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,
        0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,
        0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,0u8,
        0u8,0u8,0u8,0u8,0u8,77u8,88u8,0u8,0u8,0u8
    ];
    let d1: u8 = read_after_digest(buf[0u64..70u64], 1u64);
    let d2: u8 = read_after_digest_strict(buf[0u64..70u64], 2u64);

    let csr: [u64; 4] = [0u64, 2u64, 5u64, 9u64];
    let c_ok: bool = run_csr(3u64, csr[0u64..4u64]);

    let imm: [u64; 5] = [0u64, 0u64, 1u64, 1u64, 2u64];
    let dom: u64 = intersect_sum(4u64, 3u64, imm[0u64..5u64], 5u64);
    let dr: u64 = double_rank(5u64, 0u64);

    match r1 == 6u64 && r2 == 21u64 && d1 == 77u8 && d2 == 88u8 && c_ok && dom == 1u64 && dr == 5u64 {
        true -> 42u8,
        false -> 1u8
    }
}
"""

    def neg_case(name, src, code, needle):
        pkt, _, _, rows = encode([("app", 1)], [], [(0, src)], 0, b"main", paths=["main.omg"])
        return (name, pkt, (code, rows[0][1] + src.index(needle)))

    neg_cases = [
        neg_case(
            "omitted-subrange-span-exceeding-end-refused",
            b"""
machine sub_span(p: @[u64], start: u64, span: u64) -> u64
    requires start <= p.length && span <= p.length - start
{
    span
}

machine bad(p: @mutable [u64], count: u64) -> u64
    requires count < p.length
{
    sub_span(@p[..count], 0u64, count + 1u64)
}

machine main() -> u8 {
    mutable a: [u64; 3] = [1u64, 2u64, 3u64];
    let _r: u64 = bad(@mutable a[0u64..3u64], 1u64);
    42u8
}
""",
            2,
            b"sub_span(@p[..count]",
        ),
        neg_case(
            "call-param-upper-inclusive-index-refused",
            b"""
machine upper_bound(entries: @[u64], lo: u64, hi: u64) -> u64
    requires lo <= hi && hi <= entries.length
    ensures result >= lo && result <= hi
{
    hi
}

machine bad(entries: @[u64], start: u64) -> u64
    requires start < entries.length
{
    let end_len: u64 = upper_bound(entries, start, entries.length);
    let pos: u64 = upper_bound(entries, start, end_len);
    match pos <= end_len {
        true -> entries[pos],
        false -> 0u64
    }
}

machine main() -> u8 {
    let a: [u64; 2] = [1u64, 2u64];
    let _r: u64 = bad(a[0u64..2u64], 0u64);
    42u8
}
""",
            2,
            b"entries[pos]",
        ),
        neg_case(
            "call-param-upper-without-ensures-refused",
            b"""
machine no_ensures(entries: @[u64], lo: u64, hi: u64) -> u64
    requires lo <= hi && hi <= entries.length
{
    hi
}

machine bad(entries: @[u64], start: u64) -> u64
    requires start < entries.length
{
    let end_len: u64 = no_ensures(entries, start, entries.length);
    match start < end_len {
        true -> entries[end_len - 1u64],
        false -> 0u64
    }
}

machine main() -> u8 {
    let a: [u64; 2] = [1u64, 2u64];
    let _r: u64 = bad(a[0u64..2u64], 0u64);
    42u8
}
""",
            2,
            b"entries[end_len - 1u64]",
        ),
        neg_case(
            "diff-lit-subject-off-by-one-refused",
            b"""
machine bad(input: @[u8], offset: u64) -> u8
    requires offset <= 1000u64
{
    match offset <= input.length && 64u64 <= input.length - offset {
        false -> 0u8,
        true -> input[offset + 64u64]
    }
}

machine main() -> u8 {
    let b: [u8; 4] = [1u8, 2u8, 3u8, 4u8];
    let _x: u8 = bad(b[0u64..4u64], 0u64);
    42u8
}
""",
            2,
            b"input[offset + 64u64]",
        ),
        neg_case(
            "diff-lit-subject-mutated-base-refused",
            b"""
machine bad(input: @[u8], init: u64) -> u8 {
    mutable offset: u64 = init;
    match offset <= input.length && 65u64 <= input.length - offset {
        false -> 0u8,
        true -> {
            offset = input.length;
            match offset <= 1000u64 {
                true -> input[offset + 64u64],
                false -> 0u8
            }
        }
    }
}

machine main() -> u8 {
    let b: [u8; 4] = [1u8, 2u8, 3u8, 4u8];
    let _x: u8 = bad(b[0u64..4u64], 0u64);
    42u8
}
""",
            2,
            b"input[offset + 64u64]",
        ),
        neg_case(
            "slice-extent-equal-called-with-le-refused",
            b"""
machine need_eq(n: u64, offsets: @[u64]) -> u64
    requires n <= 64u64 && offsets.length == n + 1u64
{
    offsets[0u64]
}

machine bad(n: u64, offsets: @[u64]) -> u64
    requires n <= 64u64 && n + 1u64 <= offsets.length
{
    need_eq(n, offsets)
}

machine main() -> u8 {
    let a: [u64; 3] = [0u64, 1u64, 2u64];
    let _r: u64 = bad(1u64, a[0u64..3u64]);
    42u8
}
""",
            2,
            b"need_eq(n, offsets)",
        ),
        neg_case(
            "slice-extent-equal-off-by-one-index-refused",
            b"""
machine bad(block_count: u64, offsets: @[u64], i: u64) -> u64
    requires block_count <= 64u64 && offsets.length == block_count + 1u64 && i <= block_count
{
    transition i < block_count {
        true -> offsets[i + 2u64],
        false -> 0u64
    }
}

machine main() -> u8 {
    let a: [u64; 3] = [0u64, 1u64, 2u64];
    let _r: u64 = bad(2u64, a[0u64..3u64], 0u64);
    42u8
}
""",
            2,
            b"offsets[i + 2u64]",
        ),
        neg_case(
            "sum-pair-rank-unbounded-overflow-refused",
            b"""
machine bad(a: u64, b: u64) -> u64
    terminates by a + b
{
    transition a > 0u64 {
        true -> bad(a - 1u64, b),
        false -> b
    }
}

machine main() -> u8 {
    let _r: u64 = bad(2u64, 3u64);
    42u8
}
""",
            1,
            b"machine bad",
        ),
        neg_case(
            "sum-pair-rank-non-decreasing-self-call-refused",
            b"""
machine bad(a: u64, b: u64) -> u64
    requires a <= 10u64 && b <= 10u64
    terminates by a + b
{
    transition a > 0u64 {
        true -> bad(a, b),
        false -> b
    }
}

machine main() -> u8 {
    let _r: u64 = bad(2u64, 3u64);
    42u8
}
""",
            2,
            b"bad(a, b)",
        ),
        neg_case(
            "sum-pair-rank-increasing-other-refused",
            b"""
machine bad(a: u64, b: u64) -> u64
    requires a <= 10u64 && b <= 10u64
    terminates by a + b
{
    transition a > 0u64 && b < 10u64 {
        true -> bad(a - 1u64, b + 1u64),
        false -> b
    }
}

machine main() -> u8 {
    let _r: u64 = bad(2u64, 3u64);
    42u8
}
""",
            2,
            b"bad(a - 1u64, b + 1u64)",
        ),
    ]

    return (
        [
            ("subrange-oob-call-param-slice-diff-lit-eq-extent-and-sum-rank",
             encode([("app", 1)], [], [(0, pos_src)], 0, b"main", paths=["main.omg"])[0], 42),
        ],
        neg_cases,
    )


def mut_slice_guard_field_slice_upper_wcd_u64_diff_exit_cases():
    pos_src = rb"""
data Span [copy] {
    next_offset: u64;
}

data Lookup [copy] {
    found: bool;
    position: u64;
}

machine push_guarded(stack: @mutable [u64], stack_len: @mutable [u64], value: u64) -> bool {
    match stack_len.length > 0u64 && stack_len[0u64] < stack.length {
        false -> false,
        true -> {
            let sp: u64 = stack_len[0u64];
            stack[sp] = value;
            stack_len[0u64] = sp + 1u64;
            true
        }
    }
}

machine read_span(input: @[u8], off: u64) -> Span
    ensures result.next_offset <= input.length
{
    match off <= input.length {
        true -> Span { next_offset: off },
        false -> Span { next_offset: input.length }
    }
}

machine guarded_field_slice_add(input: @[u8]) -> u64 {
    match input.length > 1073741824u64 {
        true -> 0u64,
        false -> {
            let s: Span = read_span(input, 2u64);
            s.next_offset + 12u64
        }
    }
}

machine bounded_span_exit(input: @[u8]) -> Span
    requires input.length <= 100u64
    ensures result.next_offset <= 100u64
{
    read_span(input, 3u64)
}

machine euler_wcd(sp: u64, clock: u64, acc: u64) -> u64
    requires sp <= 65u64 && clock <= 256u64 && acc <= 1000u64
    terminates by 2u64 * (256u64 - clock) + sp
{
    transition sp > 0u64 {
        false -> acc,
        true -> match clock < 2u64 && sp < 65u64 && acc < 1000u64 {
            true -> euler_wcd(sp + 1u64, clock + 1u64, acc + 1u64),
            false -> euler_wcd(sp - 1u64, clock, acc)
        }
    }
}

machine diff_exit_lookup(blocks: @[u64], count: u64, target: u64) -> Lookup
    requires count <= blocks.length
    ensures !result.found || result.position < count
{
    match count == 0u64 {
        true -> Lookup { found: false, position: 0u64 },
        _ -> match target > 0u64 && target - 1u64 < count && blocks[target - 1u64] == target {
            true -> Lookup { found: true, position: target - 1u64 },
            _ -> Lookup { found: false, position: 0u64 }
        }
    }
}

machine main() -> u8 {
    mutable stack: [u64; 4] = [0u64, 0u64, 0u64, 0u64];
    mutable stack_len: [u64; 1] = [0u64];
    let ok1: bool = push_guarded(@mutable stack[..], @mutable stack_len[..], 77u64);
    let bytes: [u8; 4] = [1u8, 2u8, 3u8, 4u8];
    let added: u64 = guarded_field_slice_add(@bytes[..]);
    let bsp: Span = bounded_span_exit(@bytes[..]);
    let ew: u64 = euler_wcd(1u64, 0u64, 0u64);
    let blocks: [u64; 3] = [1u64, 2u64, 3u64];
    let lk: Lookup = diff_exit_lookup(@blocks[..], 3u64, 2u64);
    transition ok1 && (stack[0u64] == 77u64) && (stack_len[0u64] == 1u64) &&
        (added == 14u64) && (bsp.next_offset == 3u64) && (ew == 2u64) &&
        lk.found && (lk.position == 1u64) {
        true -> 42u8,
        false -> 1u8
    }
}
"""

    def neg_case(name, src, status, needle):
        pkt = encode([("app", 1)], [], [(0, src)], 0, b"main", paths=["main.omg"])[0]
        return (name, pkt, (status, 7 + src.index(needle)))

    neg_cases = [
        neg_case(
            "mut-slice-guard-clobbered-before-snapshot-refused",
            rb"machine bad(stack: @mutable [u64], stack_len: @mutable [u64]) -> u64 {" + b"\n"
            + rb"    match stack_len.length > 0u64 && stack_len[0u64] < stack.length {" + b"\n"
            + rb"        false -> 0u64," + b"\n"
            + rb"        true -> { stack_len[0u64] = 99u64; let sp: u64 = stack_len[0u64]; stack[sp] }" + b"\n"
            + rb"    }" + b"\n"
            + rb"}" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"stack[sp]",
        ),
        neg_case(
            "mut-slice-guard-inclusive-le-refused",
            rb"machine bad(stack: @mutable [u64], stack_len: @mutable [u64]) -> u64 {" + b"\n"
            + rb"    match stack_len.length > 0u64 && stack_len[0u64] <= stack.length {" + b"\n"
            + rb"        false -> 0u64," + b"\n"
            + rb"        true -> { let sp: u64 = stack_len[0u64]; stack[sp] }" + b"\n"
            + rb"    }" + b"\n"
            + rb"}" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"stack[sp]",
        ),
        neg_case(
            "mut-slice-guard-u64-add-clobbered-refused",
            rb"machine bad(stack: @mutable [u64], stack_len: @mutable [u64]) -> u64 {" + b"\n"
            + rb"    match stack_len.length > 0u64 && stack_len[0u64] < stack.length {" + b"\n"
            + rb"        false -> 0u64," + b"\n"
            + rb"        true -> { stack_len[0u64] = 99u64; let sp: u64 = stack_len[0u64]; sp + 1u64 }" + b"\n"
            + rb"    }" + b"\n"
            + rb"}" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"+ 1u64",
        ),
        neg_case(
            "field-slice-guard-unbounded-add-refused",
            rb"data Span [copy] { next_offset: u64; }" + b"\n"
            + rb"machine read_span(input: @[u8]) -> Span ensures result.next_offset <= input.length { Span { next_offset: input.length } }" + b"\n"
            + rb"machine bad(input: @[u8]) -> u64 { let s: Span = read_span(input); s.next_offset + 12u64 }" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"+ 12u64",
        ),
        neg_case(
            "field-const-exit-slice-too-large-refused",
            rb"data Span [copy] { next_offset: u64; }" + b"\n"
            + rb"machine read_span(input: @[u8]) -> Span ensures result.next_offset <= input.length { Span { next_offset: input.length } }" + b"\n"
            + rb"machine bad(input: @[u8]) -> Span requires input.length <= 101u64 ensures result.next_offset <= 100u64 { read_span(input) }" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"ensures result.next_offset <= 100u64",
        ),
        neg_case(
            "wcd-u64-unbounded-sp-refused",
            rb"machine bad(sp: u64, clock: u64) -> u64" + b"\n"
            + rb"    requires clock <= 256u64" + b"\n"
            + rb"    terminates by 2u64 * (256u64 - clock) + sp" + b"\n"
            + rb"{ sp }" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            1,
            b"machine bad",
        ),
        neg_case(
            "wcd-u64-missing-clock-bound-refused",
            rb"machine bad(sp: u64, clock: u64) -> u64" + b"\n"
            + rb"    requires sp <= 65u64" + b"\n"
            + rb"    terminates by 2u64 * (256u64 - clock) + sp" + b"\n"
            + rb"{ sp }" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            1,
            b"machine bad",
        ),
        neg_case(
            "wcd-u64-sp-jump-two-refused",
            rb"machine bad(sp: u64, clock: u64) -> u64" + b"\n"
            + rb"    requires sp <= 65u64 && clock <= 256u64" + b"\n"
            + rb"    terminates by 2u64 * (256u64 - clock) + sp" + b"\n"
            + rb"{ transition clock < 256u64 && sp <= 63u64 { true -> bad(sp + 2u64, clock + 1u64), false -> sp } }" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"bad(sp + 2u64, clock + 1u64)",
        ),
        neg_case(
            "diff-exit-inclusive-le-refused",
            rb"data Lookup [copy] { found: bool; position: u64; }" + b"\n"
            + rb"machine bad(count: u64, target: u64) -> Lookup ensures !result.found || result.position < count {" + b"\n"
            + rb"    match target > 0u64 && target - 1u64 <= count { true -> Lookup { found: true, position: target - 1u64 }, false -> Lookup { found: false, position: 0u64 } }" + b"\n"
            + rb"}" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"ensures !result.found || result.position < count",
        ),
        neg_case(
            "diff-exit-wrong-param-refused",
            rb"data Lookup [copy] { found: bool; position: u64; }" + b"\n"
            + rb"machine bad(count: u64, other: u64, target: u64) -> Lookup ensures !result.found || result.position < other {" + b"\n"
            + rb"    match target > 0u64 && target - 1u64 < count { true -> Lookup { found: true, position: target - 1u64 }, false -> Lookup { found: false, position: 0u64 } }" + b"\n"
            + rb"}" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"ensures !result.found || result.position < other",
        ),
    ]

    return (
        [
            ("mut-slice-guard-field-slice-upper-wcd-u64-diff-exit",
             encode([("app", 1)], [], [(0, pos_src)], 0, b"main", paths=["main.omg"])[0], 42),
        ],
        neg_cases,
    )


def slice_term_const_floor_extent_chain_and_sum_order_cases():
    pos_src = rb"""
data PathRow [copy] {
    path_start: u64;
    path_len: u64;
}

machine need_64_rem(input: @[u8], off: u64) -> bool
    requires off <= input.length && 64u64 <= input.length - off
{
    input[off + 63u64] >= 0u8
}

machine need_len_m1(blocks: @[u64], i: u64) -> bool
    requires blocks.length > 1u64 && i <= blocks.length - 1u64
{
    blocks[i] >= 0u64
}

machine need_eq_plus1(s: @[u64], n: u64) -> u64
    requires n <= 64u64 && s.length == n + 1u64
{
    s[n]
}

machine check_const_extents(buf: @[u8], blocks: @[u64]) -> u64 {
    let ok1: bool = buf.length != 64u64 || !need_64_rem(buf, 0u64);
    let ok2: bool = match blocks.length <= 1u64 {
        true -> false,
        _ -> need_len_m1(blocks, 0u64)
    };
    let v3: u64 = match blocks.length == 4u64 {
        true -> need_eq_plus1(blocks, 3u64),
        false -> 0u64
    };
    match !ok1 && ok2 {
        true -> v3,
        false -> 0u64
    }
}

machine extent_chain_idx(count: u64, out: @mutable [u64], i: u64) -> u64
    requires count <= 64u64 && count + 1u64 <= out.length && i <= count + 1u64
{
    let direct: u64 = match i < count + 1u64 {
        true -> { out[i] = 11u64; out[i] },
        _ -> 0u64
    };
    let lim: u64 = count + 1u64;
    let snap: u64 = match i < lim {
        true -> out[i],
        _ -> 0u64
    };
    match direct <= 100u64 && snap <= 100u64 {
        true -> direct + snap,
        false -> 0u64
    }
}

machine need_span(seg: @[u8], a_start: u64, len: u64) -> u64
    requires a_start + len <= seg.length
{
    len
}

machine need_strict_span(seg: @[u8], a_start: u64, len: u64) -> u64
    requires a_start + len < seg.length
{
    seg[a_start + len] as u64
}

machine sum_order_eq_field(seg: @[u8], a: PathRow, b: PathRow) -> u64 {
    match a.path_start <= 4096u64 && a.path_len <= 4096u64 && b.path_len <= 4096u64 {
        false -> 0u64,
        true -> {
            let ok: bool = a.path_len == b.path_len;
            let r1: u64 = match ok {
                true -> match a.path_start + a.path_len <= seg.length {
                    true -> need_span(seg, a.path_start, b.path_len),
                    false -> 0u64
                },
                false -> 0u64
            };
            let r2: u64 = match a.path_len < b.path_len {
                true -> match a.path_start + b.path_len <= seg.length {
                    true -> need_strict_span(seg, a.path_start, a.path_len),
                    false -> 0u64
                },
                false -> 0u64
            };
            match r1 <= 100u64 && r2 <= 300u64 {
                true -> r1 + r2,
                false -> 0u64
            }
        }
    }
}

machine main() -> u8 {
    let buf: [u8; 64] = [
        1u8,1u8,1u8,1u8,1u8,1u8,1u8,1u8, 1u8,1u8,1u8,1u8,1u8,1u8,1u8,1u8,
        1u8,1u8,1u8,1u8,1u8,1u8,1u8,1u8, 1u8,1u8,1u8,1u8,1u8,1u8,1u8,1u8,
        1u8,1u8,1u8,1u8,1u8,1u8,1u8,1u8, 1u8,1u8,1u8,1u8,1u8,1u8,1u8,1u8,
        1u8,1u8,1u8,1u8,1u8,1u8,1u8,1u8, 1u8,1u8,1u8,1u8,1u8,1u8,1u8,1u8
    ];
    let blocks: [u64; 4] = [10u64, 20u64, 30u64, 40u64];
    let c1: u64 = check_const_extents(@buf[..], @blocks[..]);
    mutable out: [u64; 4] = [0u64, 0u64, 0u64, 0u64];
    let c2: u64 = extent_chain_idx(3u64, @mutable out[..], 3u64);
    let seg: [u8; 6] = [5u8, 6u8, 7u8, 8u8, 9u8, 10u8];
    let r_eq: u64 = sum_order_eq_field(@seg[..], PathRow { path_start: 1u64, path_len: 2u64 }, PathRow { path_start: 0u64, path_len: 2u64 });
    let r_lt: u64 = sum_order_eq_field(@seg[..], PathRow { path_start: 1u64, path_len: 2u64 }, PathRow { path_start: 0u64, path_len: 3u64 });
    transition (c1 == 40u64) && (c2 == 22u64) && (r_eq == 2u64) && (r_lt == 8u64) {
        true -> 42u8,
        false -> 1u8
    }
}
"""

    def neg_case(name, src, status, needle):
        pkt = encode([("app", 1)], [], [(0, src)], 0, b"main", paths=["main.omg"])[0]
        return (name, pkt, (status, 7 + src.index(needle)))

    neg_cases = [
        neg_case(
            "const-floor-off-by-one-refused",
            rb"machine need(input: @[u8], off: u64) -> bool requires off <= input.length && 64u64 <= input.length - off { true }" + b"\n"
            + rb"machine bad(s: @[u8]) -> bool { match s.length == 63u64 { true -> need(s, 0u64), false -> false } }" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"need(s, 0u64)",
        ),
        neg_case(
            "const-floor-strict-equal-refused",
            rb"machine need(s: @[u64], i: u64) -> bool requires s.length > 0u64 && i + 1u64 < s.length { true }" + b"\n"
            + rb"machine bad(s: @[u64]) -> bool { match s.length == 1u64 { true -> need(s, 0u64), false -> false } }" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"need(s, 0u64)",
        ),
        neg_case(
            "const-equal-only-ge-refused",
            rb"machine need(s: @[u64], n: u64) -> u64 requires n <= 64u64 && s.length == n + 1u64 { n }" + b"\n"
            + rb"machine bad(s: @[u64]) -> u64 { match s.length >= 4u64 { true -> need(s, 3u64), false -> 0u64 } }" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"need(s, 3u64)",
        ),
        neg_case(
            "extent-chain-weak-le-refused",
            rb"machine bad(count: u64, out: @mutable [u64], i: u64) -> u64 requires count <= 64u64 && count + 1u64 <= out.length {" + b"\n"
            + rb"    transition i <= count + 1u64 { true -> out[i], _ -> 0u64 }" + b"\n"
            + rb"}" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"out[i]",
        ),
        neg_case(
            "extent-chain-wrong-slice-refused",
            rb"machine bad(count: u64, a: @[u64], b: @[u64], i: u64) -> u64 requires count <= 64u64 && count + 1u64 <= a.length {" + b"\n"
            + rb"    transition i < count + 1u64 { true -> b[i], _ -> 0u64 }" + b"\n"
            + rb"}" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"b[i]",
        ),
        neg_case(
            "extent-chain-mutable-count-refused",
            rb"machine bad(count: u64, out: @[u64], i: u64) -> u64 requires count <= 64u64 && count + 1u64 <= out.length {" + b"\n"
            + rb"    mutable c: u64 = count;" + b"\n"
            + rb"    match c <= 64u64 && i < c + 1u64 { true -> { c = 100u64; out[i] }, _ -> 0u64 }" + b"\n"
            + rb"}" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"out[i]",
        ),
        neg_case(
            "sum-order-reversed-direction-refused",
            rb"data P [copy] { s: u64; l: u64; }" + b"\n"
            + rb"machine need(seg: @[u8], st: u64, ln: u64) -> u64 requires st + ln <= seg.length { ln }" + b"\n"
            + rb"machine bad(seg: @[u8], a: P, b: P) -> u64 requires a.s <= 4096u64 && a.l <= 4096u64 && b.l <= 4096u64 {" + b"\n"
            + rb"    match a.l <= b.l && a.s + a.l <= seg.length { true -> need(seg, a.s, b.l), false -> 0u64 }" + b"\n"
            + rb"}" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"need(seg, a.s, b.l)",
        ),
        neg_case(
            "sum-order-strict-from-le-refused",
            rb"data P [copy] { s: u64; l: u64; }" + b"\n"
            + rb"machine need(seg: @[u8], st: u64, ln: u64) -> u64 requires st + ln < seg.length { ln }" + b"\n"
            + rb"machine bad(seg: @[u8], a: P, b: P) -> u64 requires a.s <= 4096u64 && a.l <= 4096u64 && b.l <= 4096u64 {" + b"\n"
            + rb"    match b.l <= a.l && a.s + a.l <= seg.length { true -> need(seg, a.s, b.l), false -> 0u64 }" + b"\n"
            + rb"}" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"need(seg, a.s, b.l)",
        ),
        neg_case(
            "sum-order-mutable-field-refused",
            rb"data P [copy] { s: u64; l: u64; }" + b"\n"
            + rb"machine need(seg: @[u8], st: u64, ln: u64) -> u64 requires st + ln <= seg.length { ln }" + b"\n"
            + rb"machine bad(seg: @[u8], a: P, init: P) -> u64 requires a.s <= 4096u64 && a.l <= 4096u64 {" + b"\n"
            + rb"    mutable b: P = init;" + b"\n"
            + rb"    match b.l == a.l && a.s + a.l <= seg.length { true -> { b.l = 99u64; need(seg, a.s, b.l) }, false -> 0u64 }" + b"\n"
            + rb"}" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"need(seg, a.s, b.l)",
        ),
    ]

    return (
        [
            ("slice-term-const-floor-extent-chain-and-sum-order",
             encode([("app", 1)], [], [(0, pos_src)], 0, b"main", paths=["main.omg"])[0], 42),
        ],
        neg_cases,
    )


def entry_order_slice_extent_and_strict_succ_order_cases():
    pos_src = rb"""
data Scratch [copy] {
    order: [u64; 8];
    dirty: [bool; 8];
}

machine local_slice_extent_index(n: u64, inc_offsets: @[u64], ord_i: u64, s: @mutable Scratch) -> u64
    requires n <= 8u64 && inc_offsets.length == n + 1u64 && ord_i < n
{
    let pos: u64 = s.order[ord_i];
    match pos < n && s.dirty[pos] {
        true -> {
            s.dirty[pos] = false;
            inc_offsets[pos]
        },
        _ -> 0u64
    }
}

machine sum_extent_local_index(buf: @[u64], a: u64, b: u64) -> u64
    requires a + b <= buf.length
{
    let x: u64 = 0u64;
    match x < a {
        true -> buf[x],
        _ -> 0u64
    }
}

machine init_immediate_shifted(count: u64, out: @mutable [u64], i: u64) -> u64
    requires count <= 64u64 && count + 1u64 <= out.length && i <= count + 1u64
    terminates by count + 1u64 - i
{
    transition i < count + 1u64 {
        true -> {
            out[i] = i;
            init_immediate_shifted(count, out, i + 1u64)
        },
        _ -> i
    }
}

machine need_le_len(s: @[u64], i: u64) -> u64
    requires i <= s.length
{
    i
}

machine index_below_len_plus_one(s: @[u64], i: u64) -> u64
    requires s.length <= 64u64
{
    match i < s.length + 1u64 {
        true -> need_le_len(s, i),
        _ -> 0u64
    }
}

machine main() -> u8 {
    mutable s: Scratch;
    s.order[0u64] = 2u64;
    s.dirty[2u64] = true;
    let inc: [u64; 5] = [10u64, 20u64, 30u64, 40u64, 50u64];
    let v1: u64 = local_slice_extent_index(4u64, @inc[..], 0u64, @mutable s);
    let v2: u64 = sum_extent_local_index(@inc[..], 2u64, 3u64);
    mutable out: [u64; 5] = [0u64, 0u64, 0u64, 0u64, 0u64];
    let v3: u64 = init_immediate_shifted(3u64, @mutable out[..], 0u64);
    let v4: u64 = index_below_len_plus_one(@inc[..], 5u64);
    transition (v1 == 30u64) && !s.dirty[2u64] && (v2 == 10u64) &&
        (v3 == 4u64) && (out[3u64] == 3u64) && (v4 == 5u64) {
        true -> 42u8,
        false -> 1u8
    }
}
"""

    def neg_case(name, src, status, needle):
        pkt = encode([("app", 1)], [], [(0, src)], 0, b"main", paths=["main.omg"])[0]
        return (name, pkt, (status, 7 + src.index(needle)))

    neg_cases = [
        neg_case(
            "entry-order-extent-zero-addend-not-strict-refused",
            rb"machine bad(buf: @[u64], a: u64, b: u64) -> u64 requires a + b <= buf.length {" + b"\n"
            + rb"    let pos: u64 = 0u64;" + b"\n"
            + rb"    match pos <= a { true -> buf[pos], _ -> 0u64 }" + b"\n"
            + rb"}" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"buf[pos]",
        ),
        neg_case(
            "entry-order-extent-wrong-slice-refused",
            rb"machine bad(n: u64, a: @[u64], b: @[u64]) -> u64 requires n <= 64u64 && a.length == n + 1u64 {" + b"\n"
            + rb"    let pos: u64 = 0u64;" + b"\n"
            + rb"    match pos < n { true -> b[pos], _ -> 0u64 }" + b"\n"
            + rb"}" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"b[pos]",
        ),
        neg_case(
            "strict-succ-le-guard-refused",
            rb"machine step(count: u64, i: u64) -> u64 requires count <= 64u64 && i <= count + 1u64 { i }" + b"\n"
            + rb"machine bad(count: u64, i: u64) -> u64 requires count <= 64u64 && i <= count + 1u64 {" + b"\n"
            + rb"    transition i <= count + 1u64 { true -> step(count, i + 1u64), _ -> i }" + b"\n"
            + rb"}" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"step(count, i + 1u64)",
        ),
        neg_case(
            "strict-succ-plus-two-refused",
            rb"machine need_le(i: u64, count: u64) -> u64 requires i <= count { i }" + b"\n"
            + rb"machine bad(count: u64, i: u64) -> u64 requires count <= 64u64 {" + b"\n"
            + rb"    transition i < count + 2u64 { true -> need_le(i, count), _ -> 0u64 }" + b"\n"
            + rb"}" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"need_le(i, count)",
        ),
        neg_case(
            "strict-succ-not-strict-goal-refused",
            rb"machine need_lt(i: u64, count: u64) -> u64 requires i < count { i }" + b"\n"
            + rb"machine bad(count: u64, i: u64) -> u64 requires count <= 64u64 {" + b"\n"
            + rb"    transition i < count + 1u64 { true -> need_lt(i, count), _ -> 0u64 }" + b"\n"
            + rb"}" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"need_lt(i, count)",
        ),
        neg_case(
            "strict-succ-index-strict-refused",
            rb"machine bad(s: @[u64], i: u64) -> u64 requires s.length <= 64u64 {" + b"\n"
            + rb"    match i < s.length + 1u64 { true -> s[i], _ -> 0u64 }" + b"\n"
            + rb"}" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"s[i]",
        ),
        neg_case(
            "strict-succ-rank-le-guard-refused",
            rb"machine bad(count: u64, i: u64) -> u64 requires count <= 64u64 && i <= count + 1u64 terminates by count + 1u64 - i {" + b"\n"
            + rb"    transition i <= count + 1u64 { true -> bad(count, i + 1u64), _ -> i }" + b"\n"
            + rb"}" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"bad(count, i + 1u64)",
        ),
        neg_case(
            "strict-succ-mutable-right-refused",
            rb"machine need_le(i: u64, c: u64) -> u64 requires i <= c { i }" + b"\n"
            + rb"machine bad(count: u64, i: u64) -> u64 requires count <= 64u64 {" + b"\n"
            + rb"    mutable c: u64 = count;" + b"\n"
            + rb"    match c <= 64u64 && i < c + 1u64 { true -> { c = 0u64; need_le(i, c) }, _ -> 0u64 }" + b"\n"
            + rb"}" + b"\n"
            + rb"machine main() -> u8 { 42u8 }",
            2,
            b"need_le(i, c)",
        ),
    ]

    return (
        [
            ("entry-order-slice-extent-and-strict-succ-order",
             encode([("app", 1)], [], [(0, pos_src)], 0, b"main", paths=["main.omg"])[0], 42),
        ],
        neg_cases,
    )


def entry_order_extent_strict_min_and_known_slice_term_ceiling_cases():
    # PR #122:
    # 1. entry_order_path::extent_side passes positive depth (4) to
    #    equation_term_unsigned_min, so SliceExtent edges with a positive
    #    constant addend (e.g. `n + 1u64 == offsets.length` or
    #    `1u64 + n <= offsets.length`) yield strict order `n < offsets.length`
    #    and discharge `offsets[pos + 1u64]` under `pos < n`.
    # 2. prove_slice_term_ceiling discharges `term <= ceiling` against known
    #    slice lengths (fixed arrays) and literal scalar endpoints for single
    #    parameters, slice lengths, two-parameter sums, constant addends (left
    #    or right), and positive constant multipliers.
    pos_src = (
        b"machine read_csr_end(n: u64, pos: u64, offsets: @[u64]) -> u64\n"
        b"    requires n <= 64u64 && offsets.length == n + 1u64 && pos < n\n"
        b"{\n"
        b"    offsets[pos + 1u64]\n"
        b"}\n"
        b"machine read_csr_left(n: u64, pos: u64, offsets: @[u64]) -> u64\n"
        b"    requires n <= 64u64 && 1u64 + n <= offsets.length && pos < n\n"
        b"{\n"
        b"    offsets[pos + 1u64]\n"
        b"}\n"
        b"machine take_plus_one(count: u64, out: @mutable [u64]) -> u64\n"
        b"    requires count <= 1000u64 && count + 1u64 <= out.length\n"
        b"{\n"
        b"    out[count] = count + 1u64;\n"
        b"    out[count]\n"
        b"}\n"
        b"machine take_left_one(count: u64, out: @mutable [u64]) -> u64\n"
        b"    requires count <= 1000u64 && 1u64 + count <= out.length\n"
        b"{\n"
        b"    out[count] = count + 2u64;\n"
        b"    out[count]\n"
        b"}\n"
        b"machine take_single(count: u64, out: @[u64]) -> u64\n"
        b"    requires count <= out.length\n"
        b"{\n"
        b"    count\n"
        b"}\n"
        b"machine take_scaled(count: u32, wide: @[u64]) -> u64\n"
        b"    requires count <= 1000u32 && ((count * 2u32) as u64) <= wide.length\n"
        b"{\n"
        b"    count as u64\n"
        b"}\n"
        b"machine take_slice_plus_one(sub: @[u64], out: @[u64]) -> u64\n"
        b"    requires sub.length <= 1000u64 && sub.length + 1u64 <= out.length\n"
        b"{\n"
        b"    sub.length\n"
        b"}\n"
        b"machine run_all(count: u64, c32: u32, sub: @[u64]) -> bool\n"
        b"    requires count <= 64u64 && c32 <= 64u32 && sub.length <= 64u64\n"
        b"{\n"
        b"    mutable out: [u64; 65];\n"
        b"    mutable wide: [u64; 128];\n"
        b"    let a: u64 = take_plus_one(count, @mutable out[..]);\n"
        b"    let b: u64 = take_left_one(count, @mutable out[..]);\n"
        b"    let c: u64 = take_single(count, @out[..]);\n"
        b"    let d: u64 = take_scaled(c32, @wide[..]);\n"
        b"    let e: u64 = take_slice_plus_one(sub, @out[..]);\n"
        b"    a == 5u64 && b == 6u64 && c == 4u64 && d == 4u64 && e == 4u64\n"
        b"}\n"
        b"machine main() -> u8 {\n"
        b"    let offs: [u64; 4] = [0u64, 3u64, 7u64, 11u64];\n"
        b"    let r1: u64 = read_csr_end(3u64, 2u64, @offs[..]);\n"
        b"    let r2: u64 = read_csr_left(3u64, 1u64, @offs[..]);\n"
        b"    let r3: bool = run_all(4u64, 4u32, @offs[..]);\n"
        b"    match r1 == 11u64 && r2 == 7u64 && r3 { true -> 42u8, _ -> 7u8 }\n"
        b"}\n"
    )

    def neg_case(name, src, status, needle):
        pkt = encode([("app", 1)], [], [(0, src)], 0, b"main", paths=["main.omg"])[0]
        return (name, pkt, (status, 7 + src.index(needle)))

    neg_cases = [
        neg_case(
            "extent-zero-addend-not-strict-refused",
            b"machine bad(n: u64, pos: u64, offsets: @[u64]) -> u64\n"
            b"    requires n <= 64u64 && n + 0u64 <= offsets.length && pos < n\n"
            b"{\n"
            b"    offsets[pos + 1u64]\n"
            b"}\n"
            b"machine main() -> u8 { 42u8 }",
            2,
            b"offsets[pos + 1u64]",
        ),
        neg_case(
            "extent-strict-addend-inclusive-pos-refused",
            b"machine bad(n: u64, pos: u64, offsets: @[u64]) -> u64\n"
            b"    requires n <= 64u64 && offsets.length == n + 1u64 && pos <= n\n"
            b"{\n"
            b"    offsets[pos + 1u64]\n"
            b"}\n"
            b"machine main() -> u8 { 42u8 }",
            2,
            b"offsets[pos + 1u64]",
        ),
        neg_case(
            "known-slice-const-addend-off-by-one-refused",
            b"machine take_plus_one(count: u64, out: @[u64]) -> u64\n"
            b"    requires count <= 1000u64 && count + 1u64 <= out.length { count }\n"
            b"machine bad(count: u64) -> u64 requires count <= 65u64 {\n"
            b"    mutable out: [u64; 65];\n"
            b"    take_plus_one(count, @out[..])\n"
            b"}\n"
            b"machine main() -> u8 { 42u8 }",
            2,
            b"take_plus_one(count, @out[..])",
        ),
        neg_case(
            "known-slice-const-addend-strict-refused",
            b"machine take_strict(count: u64, out: @[u64]) -> u64\n"
            b"    requires count <= 1000u64 && count + 1u64 < out.length { count }\n"
            b"machine bad(count: u64) -> u64 requires count <= 64u64 {\n"
            b"    mutable out: [u64; 65];\n"
            b"    take_strict(count, @out[..])\n"
            b"}\n"
            b"machine main() -> u8 { 42u8 }",
            2,
            b"take_strict(count, @out[..])",
        ),
        neg_case(
            "known-slice-const-addend-two-refused",
            b"machine take_plus_two(count: u64, out: @[u64]) -> u64\n"
            b"    requires count <= 1000u64 && count + 2u64 <= out.length { count }\n"
            b"machine bad(count: u64) -> u64 requires count <= 64u64 {\n"
            b"    mutable out: [u64; 65];\n"
            b"    take_plus_two(count, @out[..])\n"
            b"}\n"
            b"machine main() -> u8 { 42u8 }",
            2,
            b"take_plus_two(count, @out[..])",
        ),
        neg_case(
            "known-slice-left-const-addend-two-refused",
            b"machine take_left_two(count: u64, out: @[u64]) -> u64\n"
            b"    requires count <= 1000u64 && 2u64 + count <= out.length { count }\n"
            b"machine bad(count: u64) -> u64 requires count <= 64u64 {\n"
            b"    mutable out: [u64; 65];\n"
            b"    take_left_two(count, @out[..])\n"
            b"}\n"
            b"machine main() -> u8 { 42u8 }",
            2,
            b"take_left_two(count, @out[..])",
        ),
        neg_case(
            "known-slice-product-over-ceiling-refused",
            b"machine take_scaled(count: u32, wide: @[u64]) -> u32\n"
            b"    requires count <= 1000u32 && ((count * 2u32) as u64) <= wide.length { count }\n"
            b"machine bad(count: u32) -> u32 requires count <= 65u32 {\n"
            b"    mutable wide: [u64; 128];\n"
            b"    take_scaled(count, @wide[..])\n"
            b"}\n"
            b"machine main() -> u8 { 42u8 }",
            2,
            b"take_scaled(count, @wide[..])",
        ),
        neg_case(
            "known-slice-sublen-addend-over-ceiling-refused",
            b"machine take_sub(sub: @[u64], out: @[u64]) -> u64\n"
            b"    requires sub.length <= 1000u64 && sub.length + 1u64 <= out.length { sub.length }\n"
            b"machine bad(sub: @[u64]) -> u64 requires sub.length <= 65u64 {\n"
            b"    mutable out: [u64; 65];\n"
            b"    take_sub(sub, @out[..])\n"
            b"}\n"
            b"machine main() -> u8 { 42u8 }",
            2,
            b"take_sub(sub, @out[..])",
        ),
        neg_case(
            "known-slice-single-param-over-ceiling-refused",
            b"machine take_single(count: u64, out: @[u64]) -> u64\n"
            b"    requires count <= out.length { count }\n"
            b"machine bad(count: u64) -> u64 requires count <= 66u64 {\n"
            b"    mutable out: [u64; 65];\n"
            b"    take_single(count, @out[..])\n"
            b"}\n"
            b"machine main() -> u8 { 42u8 }",
            2,
            b"take_single(count, @out[..])",
        ),
    ]

    return (
        [
            ("entry-order-extent-strict-min-and-known-slice-term-ceiling",
             encode([("app", 1)], [], [(0, pos_src)], 0, b"main", paths=["main.omg"])[0], 42),
        ],
        neg_cases,
    )


def div_lower_cond_field_upper_and_mut_scalar_guard_cases():
    # PR #123:
    # 1. prove_bound::div_literal proves lower bounds `floor(left / value) >= minimum`
    #    from `left >= minimum * value` for unsigned dividends and positive divisors,
    #    chaining into div_upper (e.g. `(n + 63u64) / 64u64` in `1..=4`).
    # 2. local_field_value_upper extends expr_u64_upper on immutable local struct
    #    fields to conditional result-field bounds (modes 5/6 when the companion
    #    boolean flag is proved by the active guard or statement arm), MatchExpr
    #    initializers joined with omega_word_upper_max, and immutable struct aliases.
    # 3. predicate_preserved_at accepts Dereference of untouched scalar reference
    #    parameters (e.g. `$walk_len`) via preserve_entry_place, so guards on
    #    `$walk_len` survive writes to distinct non-aliasing mutable parameters
    #    and expire immediately on writes or mutating calls to `walk_len`.
    pos_src = (
        b"data Lookup [copy] { found: bool; position: u64; }\n"
        b"data Workspace { slot: u64; }\n"
        b"machine need_words(wc: u64) -> u64 requires wc >= 1u64 && wc <= 4u64 ensures result <= 4u64 { wc }\n"
        b"machine need_ge3(q: u64) -> u64 requires q >= 3u64 && q <= 10u64 ensures result <= 10u64 { q }\n"
        b"machine find_scalar(n: u64, hit: bool) -> Lookup\n"
        b"    requires n > 0u64\n"
        b"    ensures !result.found || result.position < n\n"
        b"{\n"
        b"    match hit { true -> Lookup { found: true, position: n - 1u64 }, _ -> Lookup { found: false, position: 0u64 } }\n"
        b"}\n"
        b"machine find_slice(items: @[u64], hit: bool) -> Lookup\n"
        b"    requires items.length > 0u64\n"
        b"    ensures !result.found || result.position < items.length\n"
        b"{\n"
        b"    match hit { true -> Lookup { found: true, position: items.length - 1u64 }, _ -> Lookup { found: false, position: 0u64 } }\n"
        b"}\n"
        b"machine check_div_and_cond(n: u64, x: u64, items: @[u64], same: bool) -> u64\n"
        b"    requires n <= 256u64 && x >= 24u64 && x <= 80u64 && items.length > 0u64 && items.length <= 256u64\n"
        b"{\n"
        b"    match n == 0u64 {\n"
        b"        true -> 0u64,\n"
        b"        _ -> {\n"
        b"            let wc: u64 = (n + 63u64) / 64u64;\n"
        b"            let w1: u64 = need_words(wc);\n"
        b"            let q1: u64 = need_ge3(x / 8u64);\n"
        b"            let t: Lookup = find_scalar(n, true);\n"
        b"            let s: Lookup = find_slice(items, true);\n"
        b"            match t.found && s.found {\n"
        b"                true -> {\n"
        b"                    let c: Lookup = match same { true -> t, _ -> find_scalar(n, true) };\n"
        b"                    match c.found {\n"
        b"                        true -> {\n"
        b"                            let widx: u64 = c.position / 64u64;\n"
        b"                            let p1: u64 = t.position * wc + widx;\n"
        b"                            let p2: u64 = c.position * wc;\n"
        b"                            let p3: u64 = s.position * wc;\n"
        b"                            w1 + q1 + p1 + p2 + p3\n"
        b"                        },\n"
        b"                        _ -> 0u64\n"
        b"                    }\n"
        b"                },\n"
        b"                _ -> 0u64\n"
        b"            }\n"
        b"        }\n"
        b"    }\n"
        b"}\n"
        b"machine mut_scalar_step(ws: @mutable Workspace, walk_len: @mutable u64) -> bool {\n"
        b"    transition $walk_len > 0u64 && $walk_len <= 64u64 {\n"
        b"        true -> {\n"
        b"            ws.slot = 10u64;\n"
        b"            $walk_len = $walk_len - 1u64;\n"
        b"            ws.slot == 10u64 && $walk_len == 4u64\n"
        b"        },\n"
        b"        _ -> false\n"
        b"    }\n"
        b"}\n"
        b"machine main() -> u8 {\n"
        b"    let arr: [u64; 3] = [1u64, 2u64, 3u64];\n"
        b"    let a: u64 = check_div_and_cond(5u64, 24u64, @arr[..], true);\n"
        b"    let b: u64 = check_div_and_cond(5u64, 24u64, @arr[..], false);\n"
        b"    mutable ws: Workspace = Workspace { slot: 0u64 };\n"
        b"    mutable wl: u64 = 5u64;\n"
        b"    let c: bool = mut_scalar_step(@mutable ws, @mutable wl);\n"
        b"    match a == 14u64 && b == 14u64 && c { true -> 42u8, _ -> 7u8 }\n"
        b"}\n"
    )

    def neg_case(name, src, status, needle):
        pkt = encode([("app", 1)], [], [(0, src)], 0, b"main", paths=["main.omg"])[0]
        return (name, pkt, (status, 7 + src.index(needle)))

    neg_cases = [
        neg_case(
            "div-lower-off-by-one-refused",
            b"machine need_ge1(wc: u64) -> u64 requires wc >= 1u64 { wc }\n"
            b"machine bad(n: u64) -> u64 requires n <= 256u64 {\n"
            b"    let wc: u64 = (n + 63u64) / 64u64;\n"
            b"    need_ge1(wc)\n"
            b"}\n"
            b"machine main() -> u8 { 42u8 }",
            2,
            b"need_ge1(wc)",
        ),
        neg_case(
            "div-lower-scaled-off-by-one-refused",
            b"machine need_ge3(q: u64) -> u64 requires q >= 3u64 { q }\n"
            b"machine bad(x: u64) -> u64 requires x >= 23u64 && x <= 80u64 {\n"
            b"    need_ge3(x / 8u64)\n"
            b"}\n"
            b"machine main() -> u8 { 42u8 }",
            2,
            b"need_ge3(x / 8u64)",
        ),
        neg_case(
            "cond-field-upper-unguarded-flag-refused",
            b"data Lookup [copy] { found: bool; position: u64; }\n"
            b"machine find_s(n: u64) -> Lookup ensures !result.found || result.position < n {\n"
            b"    Lookup { found: false, position: 0u64 }\n"
            b"}\n"
            b"machine bad(n: u64, wc: u64) -> u64 requires n <= 256u64 && wc <= 4u64 {\n"
            b"    let t: Lookup = find_s(n);\n"
            b"    t.position * wc\n"
            b"}\n"
            b"machine main() -> u8 { 42u8 }",
            2,
            b"* wc",
        ),
        neg_case(
            "cond-field-upper-false-flag-refused",
            b"data Lookup [copy] { found: bool; position: u64; }\n"
            b"machine find_s(n: u64) -> Lookup ensures !result.found || result.position < n {\n"
            b"    Lookup { found: false, position: 0u64 }\n"
            b"}\n"
            b"machine bad(n: u64, wc: u64) -> u64 requires n <= 256u64 && wc <= 4u64 {\n"
            b"    let t: Lookup = find_s(n);\n"
            b"    match t.found { false -> t.position * wc, true -> 0u64 }\n"
            b"}\n"
            b"machine main() -> u8 { 42u8 }",
            2,
            b"* wc",
        ),
        neg_case(
            "cond-field-match-one-unbounded-arm-refused",
            b"data Lookup [copy] { found: bool; position: u64; }\n"
            b"machine find_s(n: u64) -> Lookup ensures !result.found || result.position < n {\n"
            b"    Lookup { found: false, position: 0u64 }\n"
            b"}\n"
            b"machine bad(n: u64, wc: u64, big: u64, flag: bool) -> u64 requires n <= 256u64 && wc <= 4u64 {\n"
            b"    let t: Lookup = find_s(n);\n"
            b"    let c: Lookup = match flag { true -> t, _ -> Lookup { found: true, position: big } };\n"
            b"    match c.found { true -> c.position * wc, _ -> 0u64 }\n"
            b"}\n"
            b"machine main() -> u8 { 42u8 }",
            2,
            b"* wc",
        ),
        neg_case(
            "cond-field-mutable-alias-refused",
            b"data Lookup [copy] { found: bool; position: u64; }\n"
            b"machine find_s(n: u64) -> Lookup ensures !result.found || result.position < n {\n"
            b"    Lookup { found: false, position: 0u64 }\n"
            b"}\n"
            b"machine bad(n: u64, wc: u64, big: u64) -> u64 requires n <= 256u64 && wc <= 4u64 {\n"
            b"    mutable t: Lookup = find_s(n);\n"
            b"    t.position = big;\n"
            b"    let c: Lookup = t;\n"
            b"    match c.found { true -> c.position * wc, _ -> 0u64 }\n"
            b"}\n"
            b"machine main() -> u8 { 42u8 }",
            2,
            b"* wc",
        ),
        neg_case(
            "cond-field-slice-unguarded-flag-refused",
            b"data Lookup [copy] { found: bool; position: u64; }\n"
            b"machine find_sl(items: @[u64]) -> Lookup ensures !result.found || result.position < items.length {\n"
            b"    Lookup { found: false, position: 0u64 }\n"
            b"}\n"
            b"machine bad(items: @[u64], wc: u64) -> u64 requires items.length <= 256u64 && wc <= 4u64 {\n"
            b"    let r: Lookup = find_sl(items);\n"
            b"    r.position * wc\n"
            b"}\n"
            b"machine main() -> u8 { 42u8 }",
            2,
            b"* wc",
        ),
        neg_case(
            "mut-scalar-guard-invalidated-by-write-refused",
            b"machine bad(walk_len: @mutable u64) -> u64 {\n"
            b"    transition $walk_len > 0u64 {\n"
            b"        true -> {\n"
            b"            $walk_len = 0u64;\n"
            b"            $walk_len - 1u64\n"
            b"        },\n"
            b"        _ -> 0u64\n"
            b"    }\n"
            b"}\n"
            b"machine main() -> u8 { 42u8 }",
            2,
            b"- 1u64",
        ),
        neg_case(
            "mut-scalar-guard-invalidated-by-call-refused",
            b"machine zero_it(v: @mutable u64) { $v = 0u64; }\n"
            b"machine bad(walk_len: @mutable u64) -> u64 {\n"
            b"    transition $walk_len > 0u64 {\n"
            b"        true -> {\n"
            b"            zero_it(walk_len);\n"
            b"            $walk_len - 1u64\n"
            b"        },\n"
            b"        _ -> 0u64\n"
            b"    }\n"
            b"}\n"
            b"machine main() -> u8 { 42u8 }",
            2,
            b"- 1u64",
        ),
    ]

    return (
        [
            ("div-lower-cond-field-upper-and-mut-scalar-guard",
             encode([("app", 1)], [], [(0, pos_src)], 0, b"main", paths=["main.omg"])[0], 42),
        ],
        neg_cases,
    )


def sibling_arm_isolation_and_impure_short_circuit_cases():
    # PR #124:
    # 1. check_transition_statements isolates branch facts and call effects across
    #    mutually exclusive true/otherwise arms of statement MatchTest (restoring
    #    branch scope and rewinding true-arm call effects for the fallback arm, then
    #    unrewinding true-arm call effects via OmegaCallEffects::unrewind_arm after
    #    MatchEnd/ArmJoin so post-match code sees both arms conservatively).
    # 2. preserve_entry_place and preserve_statement_arm_range walk backward tracking
    #    active enclosing_match_edges so writes in mutually exclusive sibling true arms
    #    are skipped while writes in closed inner matches are still caught.
    # 3. impure_condition_implies extracts pure post-evaluation right operands of
    #    impure short-circuit conditions (`A || B` when false, `A && B` when true,
    #    and `!X`) for preserved mutable places in statement-match arms.
    pos_src = (
        b"data Ws { a: u64; b: [u32; 64]; }\n"
        b"machine touch(ws: @mutable Ws) -> bool { ws.a = 1u64; true }\n"
        b"machine zero_it(v: @mutable u64) { $v = 0u64; }\n"
        b"machine impure_sc_or(ws: @mutable Ws, wl: @mutable u64) -> u64 {\n"
        b"    transition $wl > 0u64 && $wl <= 64u64 {\n"
        b"        true -> match !touch(ws) || $wl >= 64u64 {\n"
        b"            true -> 0u64,\n"
        b"            _ -> {\n"
        b"                ws.b[$wl] = 11u32;\n"
        b"                ws.b[$wl] as u64\n"
        b"            }\n"
        b"        },\n"
        b"        _ -> 0u64\n"
        b"    }\n"
        b"}\n"
        b"machine impure_sc_and(ws: @mutable Ws, wl: @mutable u64) -> u64 {\n"
        b"    transition true {\n"
        b"        true -> match touch(ws) && $wl < 64u64 {\n"
        b"            true -> {\n"
        b"                ws.b[$wl] = 13u32;\n"
        b"                ws.b[$wl] as u64\n"
        b"            },\n"
        b"            _ -> 0u64\n"
        b"        }\n"
        b"    }\n"
        b"}\n"
        b"machine sibling_isolated(ws: @mutable Ws, wl: @mutable u64, branch: bool) -> u64 {\n"
        b"    transition $wl > 0u64 && $wl <= 64u64 {\n"
        b"        true -> match branch {\n"
        b"            true -> {\n"
        b"                ws.a = 9u64;\n"
        b"                zero_it(wl);\n"
        b"                $wl = 0u64;\n"
        b"                1u64\n"
        b"            },\n"
        b"            _ -> {\n"
        b"                ws.a = 2u64;\n"
        b"                let next_wl: u64 = $wl - 1u64;\n"
        b"                $wl = next_wl;\n"
        b"                next_wl + 10u64\n"
        b"            }\n"
        b"        },\n"
        b"        _ -> 0u64\n"
        b"    }\n"
        b"}\n"
        b"machine nested_stmt_sibling(wl: @mutable u64, branch: bool) -> u64 {\n"
        b"    match $wl > 0u64 && $wl <= 64u64 {\n"
        b"        true -> match branch {\n"
        b"            true -> {\n"
        b"                $wl = 0u64;\n"
        b"                0u64\n"
        b"            },\n"
        b"            _ -> {\n"
        b"                let next_wl: u64 = $wl - 1u64;\n"
        b"                $wl = next_wl;\n"
        b"                next_wl + 1u64\n"
        b"            }\n"
        b"        },\n"
        b"        _ -> 0u64\n"
        b"    }\n"
        b"}\n"
        b"machine main() -> u8 {\n"
        b"    mutable ws: Ws;\n"
        b"    mutable wl: u64 = 5u64;\n"
        b"    let r1: u64 = impure_sc_or(@mutable ws, @mutable wl);\n"
        b"    let r2: u64 = impure_sc_and(@mutable ws, @mutable wl);\n"
        b"    let r3: u64 = sibling_isolated(@mutable ws, @mutable wl, false);\n"
        b"    let r4: u64 = nested_stmt_sibling(@mutable wl, false);\n"
        b"    // r1=11, r2=13, r3=(5-1)+10=14 (wl=4), r4=(4-1)+1=4 -> 11+13+14+4 = 42\n"
        b"    match r1 == 11u64 && r2 == 13u64 && r3 == 14u64 && r4 == 4u64 { true -> 42u8, _ -> 7u8 }\n"
        b"}\n"
    )

    def neg_case(name, src, status, needle):
        pkt = encode([("app", 1)], [], [(0, src)], 0, b"main", paths=["main.omg"])[0]
        return (name, pkt, (status, 7 + src.index(needle)))

    neg_cases = [
        neg_case(
            "impure-or-right-side-impure-refused",
            b"data Ws { b: [u32; 64]; }\n"
            b"machine mutate(v: @mutable u64) -> bool { $v = 64u64; true }\n"
            b"machine bad(ws: @mutable Ws, wl: @mutable u64) -> u64 {\n"
            b"    transition true {\n"
            b"        true -> match $wl >= 64u64 || !mutate(wl) {\n"
            b"            true -> 0u64,\n"
            b"            _ -> {\n"
            b"                ws.b[$wl] = 1u32;\n"
            b"                1u64\n"
            b"            }\n"
            b"        }\n"
            b"    }\n"
            b"}\n"
            b"machine main() -> u8 { 42u8 }",
            2,
            b"machine bad(",
        ),
        neg_case(
            "impure-and-right-side-impure-refused",
            b"data Ws { b: [u32; 64]; }\n"
            b"machine mutate(v: @mutable u64) -> bool { $v = 64u64; true }\n"
            b"machine bad(ws: @mutable Ws, wl: @mutable u64) -> u64 {\n"
            b"    transition true {\n"
            b"        true -> match $wl < 64u64 && mutate(wl) {\n"
            b"            true -> {\n"
            b"                ws.b[$wl] = 1u32;\n"
            b"                1u64\n"
            b"            },\n"
            b"            _ -> 0u64\n"
            b"        }\n"
            b"    }\n"
            b"}\n"
            b"machine main() -> u8 { 42u8 }",
            2,
            b"machine bad(",
        ),
        neg_case(
            "impure-or-true-arm-refused",
            b"data Ws { a: u64; b: [u32; 64]; }\n"
            b"machine touch(ws: @mutable Ws) -> bool { ws.a = 1u64; true }\n"
            b"machine bad(ws: @mutable Ws, wl: @mutable u64) -> u64 {\n"
            b"    transition true {\n"
            b"        true -> match !touch(ws) || $wl < 64u64 {\n"
            b"            true -> {\n"
            b"                ws.b[$wl] = 1u32;\n"
            b"                1u64\n"
            b"            },\n"
            b"            _ -> 0u64\n"
            b"        }\n"
            b"    }\n"
            b"}\n"
            b"machine main() -> u8 { 42u8 }",
            2,
            b"machine bad(",
        ),
        neg_case(
            "impure-and-false-arm-refused",
            b"data Ws { a: u64; b: [u32; 64]; }\n"
            b"machine touch(ws: @mutable Ws) -> bool { ws.a = 1u64; true }\n"
            b"machine bad(ws: @mutable Ws, wl: @mutable u64) -> u64 {\n"
            b"    transition true {\n"
            b"        true -> match touch(ws) && $wl >= 64u64 {\n"
            b"            true -> 0u64,\n"
            b"            _ -> {\n"
            b"                ws.b[$wl] = 1u32;\n"
            b"                1u64\n"
            b"            }\n"
            b"        }\n"
            b"    }\n"
            b"}\n"
            b"machine main() -> u8 { 42u8 }",
            2,
            b"machine bad(",
        ),
        neg_case(
            "impure-or-mutated-in-arm-refused",
            b"data Ws { a: u64; b: [u32; 64]; }\n"
            b"machine touch(ws: @mutable Ws) -> bool { ws.a = 1u64; true }\n"
            b"machine bad(ws: @mutable Ws, wl: @mutable u64) -> u64 {\n"
            b"    transition true {\n"
            b"        true -> match !touch(ws) || $wl >= 64u64 {\n"
            b"            true -> 0u64,\n"
            b"            _ -> {\n"
            b"                $wl = 64u64;\n"
            b"                ws.b[$wl] = 1u32;\n"
            b"                1u64\n"
            b"            }\n"
            b"        }\n"
            b"    }\n"
            b"}\n"
            b"machine main() -> u8 { 42u8 }",
            2,
            b"machine bad(",
        ),
        neg_case(
            "closed-inner-match-true-arm-write-refused",
            b"machine bad(wl: @mutable u64, flag: bool) -> u64 {\n"
            b"    transition $wl > 0u64 {\n"
            b"        true -> {\n"
            b"            match flag { true -> { $wl = 0u64; }, _ -> {} };\n"
            b"            $wl - 1u64\n"
            b"        },\n"
            b"        _ -> 0u64\n"
            b"    }\n"
            b"}\n"
            b"machine main() -> u8 { 42u8 }",
            2,
            b"- 1u64",
        ),
        neg_case(
            "closed-inner-match-true-arm-call-refused",
            b"machine zero_it(v: @mutable u64) { $v = 0u64; }\n"
            b"machine bad(wl: @mutable u64, flag: bool) -> u64 {\n"
            b"    transition $wl > 0u64 {\n"
            b"        true -> {\n"
            b"            match flag { true -> { zero_it(wl); }, _ -> {} };\n"
            b"            $wl - 1u64\n"
            b"        },\n"
            b"        _ -> 0u64\n"
            b"    }\n"
            b"}\n"
            b"machine main() -> u8 { 42u8 }",
            2,
            b"- 1u64",
        ),
        neg_case(
            "closed-inner-match-else-arm-write-refused",
            b"machine bad(wl: @mutable u64, flag: bool) -> u64 {\n"
            b"    transition $wl > 0u64 {\n"
            b"        true -> {\n"
            b"            match flag { true -> {}, _ -> { $wl = 0u64; } };\n"
            b"            $wl - 1u64\n"
            b"        },\n"
            b"        _ -> 0u64\n"
            b"    }\n"
            b"}\n"
            b"machine main() -> u8 { 42u8 }",
            2,
            b"- 1u64",
        ),
        neg_case(
            "closed-inner-stmt-arm-range-write-refused",
            b"machine bad(wl: @mutable u64, flag: bool) -> u64 {\n"
            b"    match $wl > 0u64 {\n"
            b"        true -> {\n"
            b"            match flag { true -> { $wl = 0u64; }, _ -> {} };\n"
            b"            $wl - 1u64\n"
            b"        },\n"
            b"        _ -> 0u64\n"
            b"    }\n"
            b"}\n"
            b"machine main() -> u8 { 42u8 }",
            2,
            b"- 1u64",
        ),
    ]

    return (
        [
            ("sibling-arm-isolation-and-impure-short-circuit",
             encode([("app", 1)], [], [(0, pos_src)], 0, b"main", paths=["main.omg"])[0], 42),
        ],
        neg_cases,
    )


def record_consts_and_case_arm_transitions_cases():
    def neg_case(name, src, status, needle):
        pkt, _, _, _ = encode([("app", 1)], [], [(0, src)], 0, b"main", paths=["main.omg"])
        idx = src.index(needle)
        arena_len = int.from_bytes(pkt[32:36], "little")
        arena = pkt[-arena_len:]
        src_start = arena.index(src)
        return (name, pkt, (status, src_start + idx))

    pos_src = rb"""
const BASE_TAG: u32 = 5u32;

data Pair [copy] {
    a: u32;
    b: u32;
}

data Bounded [copy] requires x <= 10u32 {
    x: u32;
}

data Envelope [copy] {
    pair: Pair;
    bounded: Bounded;
    tag: u32;
    label: [u8; 4];
    nums: [u32; 2];
}

data Kind [copy] {
    case None;
    case Leaf(val: u32);
    case Node(left: Pair, offset: u32);
}

const DEFAULT_PAIR: Pair = Pair { a: 3u32, b: 4u32 };
const ALIAS_PAIR: Pair = DEFAULT_PAIR;
const PARTIAL_PAIR: Pair = Pair { a: 9u32, .. };
const VALID_BOUNDED: Bounded = Bounded { x: 10u32 };
const FULL_ENV: Envelope = Envelope {
    pair: ALIAS_PAIR,
    bounded: VALID_BOUNDED,
    tag: BASE_TAG + 2u32,
    label: "abcd",
    nums: [11u32, 13u32]
};
const KIND_NONE: Kind = Kind::None;
const KIND_LEAF: Kind = Kind::Leaf { val: 19u32 };
const KIND_NODE: Kind = Kind::Node { left: DEFAULT_PAIR, offset: 6u32 };

machine sum_pair(p: Pair) -> u32
    requires p.a <= 100u32 && p.b <= 100u32
{
    p.a + p.b
}
machine echo_env() -> Envelope { FULL_ENV }

machine eval_kind_tail(window: @[u64], k: Kind, flag: bool) -> u64 {
    transition window.length >= 2u64 {
        false -> 0u64,
        true -> {
            let first: u64 = window[0u64];
            match k {
                Kind::Node { left, offset } -> {
                    let base: u64 = (left.a as u64) + (left.b as u64) + (offset as u64);
                    transition flag && first > 0u64 && first <= 100u64 {
                        true -> visit(window, 2u64, base + first),
                        false -> base
                    }
                },
                Kind::Leaf { val } -> {
                    let v: u64 = val as u64;
                    transition {
                        v >= 10u64 -> visit(window, 2u64, v + 1u64),
                        _ -> v
                    }
                },
                Kind::None -> 1u64
            }
        }
    }

    machine visit(w: @[u64], cursor: u64, acc: u64) -> u64
        requires 2u64 <= cursor && cursor <= w.length
        terminates by w.length - cursor
    {
        transition cursor < w.length {
            false -> acc,
            true -> {
                let step: u64 = w[cursor];
                match step < 100u64 && acc < 1000u64 {
                    true -> visit(w, cursor + 1u64, acc + step),
                    false -> acc
                }
            }
        }
    }
}

machine nested_match_tail(flag: bool, k: Kind) -> u64 {
    match flag {
        true ->
            match k {
                Kind::Leaf { val } -> {
                    let doubled: u64 = (val as u64) + (val as u64);
                    transition doubled > 20u64 {
                        true -> finish(doubled),
                        false -> 0u64
                    }
                },
                _ -> 0u64
            },
        false -> 0u64
    }

    machine finish(v: u64) -> u64 { v }
}

machine main() -> u8 {
    let env: Envelope = echo_env();
    let part: Pair = PARTIAL_PAIR;
    let ap: Pair = ALIAS_PAIR;
    let s1: u32 = match ap.a <= 100u32 && ap.b <= 100u32 { true -> sum_pair(ap), false -> 0u32 };
    let win: [u64; 3] = [10u64, 20u64, 5u64];
    let r_node: u64 = eval_kind_tail(@win[..], KIND_NODE, true);
    let r_leaf: u64 = eval_kind_tail(@win[..], KIND_LEAF, false);
    let r_none: u64 = eval_kind_tail(@win[..], KIND_NONE, true);
    let r_nested: u64 = nested_match_tail(true, KIND_LEAF);
    match s1 == 7u32 && part.a == 9u32 && part.b == 0u32 &&
        env.pair.a == 3u32 && env.pair.b == 4u32 &&
        env.bounded.x == 10u32 && env.tag == 7u32 &&
        env.label[0u64] == 97u8 && env.label[3u64] == 100u8 &&
        env.nums[0u64] == 11u32 && env.nums[1u64] == 13u32 &&
        r_node == 28u64 && r_leaf == 25u64 && r_none == 1u64 && r_nested == 38u64 {
        true -> 42u8,
        false -> 1u8
    }
}
"""

    types_unit = rb"""
public data SymbolKey [copy] {
    arena_index: u32;
    generation: u32;
}

public const NO_SYMBOL_KEY: SymbolKey = SymbolKey {
    arena_index: 0u32,
    generation: 7u32
};
"""

    main_unit = rb"""
use types.omg as demand_types;

const CALL_KIND_GENERAL: u8 = 2u8;

data PlannedCallKey [copy] {
    program_kind: u8;
    requester_symbol: |demand_types|::SymbolKey;
    target_symbol: |demand_types|::SymbolKey;
    argument_fingerprint: u64;
}

const EMPTY_PLANNED_CALL: PlannedCallKey = PlannedCallKey {
    program_kind: CALL_KIND_GENERAL,
    requester_symbol: |demand_types|::NO_SYMBOL_KEY,
    target_symbol: |demand_types|::NO_SYMBOL_KEY,
    argument_fingerprint: 9u64
};

machine main() -> u8 {
    let key: PlannedCallKey = EMPTY_PLANNED_CALL;
    match key.program_kind == 2u8 && key.requester_symbol.arena_index == 0u32 &&
        key.requester_symbol.generation == 7u32 && key.target_symbol.generation == 7u32 &&
        key.argument_fingerprint == 9u64 {
        true -> 42u8,
        false -> 1u8
    }
}
"""

    multi_pkt, _, _, _ = encode(
        [("app", 1)],
        [],
        [(0, types_unit), (0, main_unit)],
        1,
        b"main",
        paths=["types.omg", "main.omg"],
    )

    neg_cases = [
        neg_case(
            "record-const-missing-field-rejected",
            b"data Pair [copy] { a: u32; b: u32; }\n"
            b"const BAD: Pair = Pair { a: 1u32 };\n"
            b"machine main() -> u8 { let _p: Pair = BAD; 42u8 }",
            1,
            b"Pair { a: 1u32 }",
        ),
        neg_case(
            "record-const-unknown-field-rejected",
            b"data Pair [copy] { a: u32; b: u32; }\n"
            b"const BAD: Pair = Pair { a: 1u32, c: 2u32 };\n"
            b"machine main() -> u8 { let _p: Pair = BAD; 42u8 }",
            1,
            b"c: 2u32",
        ),
        neg_case(
            "record-const-duplicate-field-rejected",
            b"data Pair [copy] { a: u32; b: u32; }\n"
            b"const BAD: Pair = Pair { a: 1u32, a: 2u32 };\n"
            b"machine main() -> u8 { let _p: Pair = BAD; 42u8 }",
            1,
            b"a: 2u32",
        ),
        neg_case(
            "record-const-wrong-type-rejected",
            b"data Pair [copy] { a: u32; b: u32; }\n"
            b"data Other [copy] { a: u32; b: u32; }\n"
            b"const BAD: Pair = Other { a: 1u32, b: 2u32 };\n"
            b"machine main() -> u8 { let _p: Pair = BAD; 42u8 }",
            1,
            b"Other { a: 1u32",
        ),
        neg_case(
            "record-const-field-bound-violation-rejected",
            b"data Bounded [copy] requires x <= 10u32 { x: u32; }\n"
            b"const BAD: Bounded = Bounded { x: 11u32 };\n"
            b"machine main() -> u8 { let _b: Bounded = BAD; 42u8 }",
            1,
            b"const BAD:",
        ),
        neg_case(
            "record-const-cycle-rejected",
            b"data Pair [copy] { a: u32; b: u32; }\n"
            b"const A: Pair = B;\n"
            b"const B: Pair = A;\n"
            b"machine main() -> u8 { let _p: Pair = A; 42u8 }",
            1,
            b"A: Pair = B",
        ),
        neg_case(
            "record-const-affine-refused",
            b"data Aff { x: u32; }\n"
            b"const BAD: Aff = Aff { x: 1u32 };\n"
            b"machine main() -> u8 { 42u8 }",
            2,
            b"const BAD:",
        ),
        neg_case(
            "case-arm-transition-in-let-init-refused",
            b"data K [copy] { case A; case B; }\n"
            b"machine bad(k: K, flag: bool) -> u64 {\n"
            b"    let v: u64 = match k {\n"
            b"        K::A -> {\n"
            b"            transition flag { true -> 1u64, false -> 2u64 }\n"
            b"        },\n"
            b"        K::B -> 3u64\n"
            b"    };\n"
            b"    v\n"
            b"}\n"
            b"machine main() -> u8 { 42u8 }",
            2,
            b"{\n            transition flag",
        ),
        neg_case(
            "case-arm-transition-non-exhaustive-rejected",
            b"data K [copy] { case A; case B; }\n"
            b"machine bad(k: K, flag: bool) -> u64 {\n"
            b"    match k {\n"
            b"        K::A -> {\n"
            b"            transition flag { true -> 1u64 }\n"
            b"        },\n"
            b"        K::B -> 3u64\n"
            b"    }\n"
            b"}\n"
            b"machine main() -> u8 { 42u8 }",
            1,
            b"-> 1u64",
        ),
        neg_case(
            "case-arm-transition-unproved-requires-refused",
            b"data K [copy] { case A(x: u64); case B; }\n"
            b"machine bad(k: K, flag: bool) -> u64 {\n"
            b"    match k {\n"
            b"        K::A { x } -> {\n"
            b"            transition flag {\n"
            b"                true -> step(x),\n"
            b"                false -> 0u64\n"
            b"            }\n"
            b"        },\n"
            b"        K::B -> 0u64\n"
            b"    }\n"
            b"    machine step(v: u64) -> u64 requires v < 10u64 { v }\n"
            b"}\n"
            b"machine main() -> u8 { 42u8 }",
            2,
            b"step(x)",
        ),
    ]

    return (
        [
            ("record-consts-and-case-arm-transitions",
             encode([("app", 1)], [], [(0, pos_src)], 0, b"main", paths=["main.omg"])[0], 42),
            ("cross-unit-record-const-composition", multi_pkt, 42),
        ],
        neg_cases,
    )


def const_fields_payload_sum_membership_and_case_match_result_bounds_cases():
    def neg_case(name, src, status, needle):
        pkt, _, _, _ = encode([("app", 1)], [], [(0, src)], 0, b"main", paths=["main.omg"])
        idx = src.index(needle)
        arena_len = int.from_bytes(pkt[32:36], "little")
        arena = pkt[-arena_len:]
        src_start = arena.index(src)
        return (name, pkt, (status, src_start + idx))

    pos_const_and_sum = b"""
data Inner [copy] {
    token: u32;
    flag: bool;
}
data Outer [copy] {
    inner: Inner;
    id: u64;
    bytes: [u8; 4];
}
const CFG: Outer = Outer {
    inner: Inner { token: 40u32, flag: true },
    id: 2u64,
    bytes: [1u8, 2u8, 3u8, 4u8]
};
const Outer::ALT: Outer = Outer {
    inner: Inner { token: 7u32, flag: false },
    id: 9u64,
    bytes: [5u8, 6u8, 7u8, 8u8]
};
data Shadow [copy] {
    val: u8;
}
data AccessKind [copy] {
    case ByteRead(source: u32);
    case ByteWrite(dest: u32);
    case Barrier;
}
machine shadowed() -> u8 reaches none {
    let CFG: Shadow = Shadow { val: 42u8 };
    CFG.val
}
machine main() -> u8 reaches none {
    let tok: u32 = CFG.inner.token;
    let id: u64 = CFG.id;
    let flag: bool = CFG.inner.flag;
    let copied_inner: Inner = CFG.inner;
    let copied_bytes: [u8; 4] = CFG.bytes;
    let alt_tok: u32 = Outer::ALT.inner.token;
    let sh: u8 = shadowed();
    let k1: AccessKind = AccessKind::ByteRead { source: 11u32 };
    let k2: AccessKind = AccessKind::Barrier;
    let m1: bool = k1 in AccessKind::ByteRead;
    let m2: bool = !(k1 in AccessKind::ByteWrite);
    let m3: bool = k2 in AccessKind::Barrier && !(k2 in AccessKind::ByteRead);
    match tok == 40u32 && id == 2u64 && flag && copied_inner.token == 40u32 &&
        copied_bytes[3] == 4u8 && alt_tok == 7u32 && sh == 42u8 && m1 && m2 && m3 {
        true -> 42u8,
        false -> 1u8
    }
}
"""

    pos_bounds = b"""
data InstKind [copy] {
    case LitFalse;
    case LitTrue;
    case Other;
}
data Inst [copy] {
    kind: InstKind;
    val: u64;
}
data Counts [copy] {
    lit_count: u64;
    kept_min: u64;
    instance_count: u64;
    clean: bool;
}
machine scan_insts(
    xs: @[Inst],
    out: @mutable [u64],
    idx: u64,
    lits: u64,
    floor: u64
) -> Counts
    reaches none
    requires idx <= xs.length
    requires lits <= idx
    requires out.length >= xs.length
    requires floor <= lits
    ensures result.lit_count <= xs.length
    ensures result.kept_min >= floor
    ensures result.instance_count == 0u64
    ensures result.clean == true
    terminates by xs.length - idx
{
    transition idx < xs.length {
        false -> Counts { lit_count: lits, kept_min: lits, instance_count: 0u64, clean: true },
        true -> {
            let row: Inst = xs[idx];
            match row.kind {
                InstKind::LitFalse -> {
                    out[lits] = row.val;
                    scan_insts(xs, out, idx + 1u64, lits + 1u64, floor)
                },
                InstKind::LitTrue -> {
                    out[lits] = row.val;
                    scan_insts(xs, out, idx + 1u64, lits + 1u64, floor)
                },
                InstKind::Other -> scan_insts(xs, out, idx + 1u64, lits, floor)
            }
        }
    }
}
machine main() -> u8 reaches none {
    let xs: [Inst; 3] = [
        Inst { kind: InstKind::LitTrue, val: 10u64 },
        Inst { kind: InstKind::Other, val: 99u64 },
        Inst { kind: InstKind::LitFalse, val: 32u64 }
    ];
    mutable out: [u64; 3] = [0u64, 0u64, 0u64];
    let c: Counts = scan_insts(@xs[..], @mutable out[..], 0u64, 0u64, 0u64);
    match c.lit_count == 2u64 && c.kept_min == 2u64 && c.instance_count == 0u64 &&
        c.clean && out[0] == 10u64 && out[1] == 32u64 {
        true -> 42u8,
        false -> 1u8
    }
}
"""

    defs_unit = b"""
public data Span [copy] {
    start_offset: u64;
    end_offset: u64;
}
public const EMPTY_SPAN: Span = Span { start_offset: 0u64, end_offset: 42u64 };
"""
    use_unit = b"""
use defs.omg as defs;
machine main() -> u8 reaches none {
    match |defs|::EMPTY_SPAN.start_offset == 0u64 && |defs|::EMPTY_SPAN.end_offset == 42u64 {
        true -> 42u8,
        false -> 1u8
    }
}
"""
    cross_pkt = encode(
        [("app", 1)],
        [],
        [(0, defs_unit), (0, use_unit)],
        1,
        b"main",
        paths=["defs.omg", "main.omg"],
    )[0]

    neg_cases = [
        neg_case(
            "const-field-missing-rejected",
            b"data R [copy] { token: u32; }\n"
            b"const C: R = R { token: 1u32 };\n"
            b"machine main() -> u8 reaches none { let _x: u32 = C.missing; 42u8 }",
            1,
            b"missing",
        ),
        neg_case(
            "const-field-type-mismatch-rejected",
            b"data R [copy] { token: u32; }\n"
            b"const C: R = R { token: 1u32 };\n"
            b"machine main() -> u8 reaches none { let _x: u64 = C.token; 42u8 }",
            1,
            b"token; 42u8",
        ),
        neg_case(
            "const-field-write-rejected",
            b"data R [copy] { token: u32; }\n"
            b"const C: R = R { token: 1u32 };\n"
            b"machine main() -> u8 reaches none { C.token = 2u32; 42u8 }",
            1,
            b"C.token = 2u32",
        ),
        neg_case(
            "const-field-on-sum-const-rejected",
            b"data S [copy] { case A(x: u32); case B; }\n"
            b"const SC: S = S::A { x: 1u32 };\n"
            b"machine main() -> u8 reaches none { let _x: u32 = SC.x; 42u8 }",
            1,
            b"x; 42u8",
        ),
        neg_case(
            "const-field-on-scalar-const-rejected",
            b"const N: u64 = 5u64;\n"
            b"machine main() -> u8 reaches none { let _x: u64 = N.field; 42u8 }",
            1,
            b"field",
        ),
        neg_case(
            "payload-sum-membership-wrong-subject-rejected",
            b"data A [copy] { case X(v: u32); case Y; }\n"
            b"data B [copy] { case X(v: u32); case Y; }\n"
            b"machine main() -> u8 reaches none {\n"
            b"    let a: A = A::X { v: 1u32 };\n"
            b"    let _ok: bool = a in B::X;\n"
            b"    42u8\n"
            b"}",
            1,
            b"in B::X",
        ),
        neg_case(
            "payload-sum-membership-unknown-case-rejected",
            b"data A [copy] { case X(v: u32); case Y; }\n"
            b"machine main() -> u8 reaches none {\n"
            b"    let a: A = A::X { v: 1u32 };\n"
            b"    let _ok: bool = a in A::Z;\n"
            b"    42u8\n"
            b"}",
            1,
            b"Z;",
        ),
        neg_case(
            "payload-sum-equality-still-refused",
            b"data A [copy] { case X(v: u32); case Y; }\n"
            b"machine main() -> u8 reaches none {\n"
            b"    let a: A = A::X { v: 1u32 };\n"
            b"    let b: A = A::X { v: 2u32 };\n"
            b"    let _eq: bool = a == b;\n"
            b"    42u8\n"
            b"}",
            2,
            b"== b",
        ),
        neg_case(
            "exact-const-call-value-mismatch-refused",
            b"data C [copy] { count: u64; }\n"
            b"machine helper() -> C reaches none ensures result.count == 1u64 { C { count: 1u64 } }\n"
            b"machine bad() -> C reaches none ensures result.count == 0u64 { helper() }\n"
            b"machine main() -> u8 reaches none { 42u8 }",
            2,
            b"ensures result.count == 0u64",
        ),
        neg_case(
            "exact-const-bool-call-mismatch-refused",
            b"data C [copy] { ok: bool; }\n"
            b"machine helper() -> C reaches none ensures result.ok == false { C { ok: false } }\n"
            b"machine bad() -> C reaches none ensures result.ok == true { helper() }\n"
            b"machine main() -> u8 reaches none { 42u8 }",
            2,
            b"ensures result.ok == true",
        ),
        neg_case(
            "exact-const-upper-bound-not-exact-refused",
            b"data C [copy] { count: u64; }\n"
            b"machine helper() -> C reaches none ensures result.count <= 1u64 { C { count: 0u64 } }\n"
            b"machine bad() -> C reaches none ensures result.count == 0u64 { helper() }\n"
            b"machine main() -> u8 reaches none { 42u8 }",
            2,
            b"ensures result.count == 0u64",
        ),
        neg_case(
            "case-match-field-upper-unproved-refused",
            b"data K [copy] { case A; case B; }\n"
            b"data R [copy] { n: u64; }\n"
            b"machine bad(k: K, xs: @[u64], extra: u64) -> R reaches none\n"
            b"    ensures result.n <= xs.length\n"
            b"{\n"
            b"    match k {\n"
            b"        K::A -> { R { n: 0u64 } },\n"
            b"        K::B -> { R { n: extra } }\n"
            b"    }\n"
            b"}\n"
            b"machine main() -> u8 reaches none { 42u8 }",
            2,
            b"ensures result.n <= xs.length",
        ),
    ]

    return (
        [
            ("const-field-chains-and-payload-sum-membership",
             encode([("app", 1)], [], [(0, pos_const_and_sum)], 0, b"main", paths=["main.omg"])[0], 42),
            ("recursive-exact-const-and-case-match-field-bounds",
             encode([("app", 1)], [], [(0, pos_bounds)], 0, b"main", paths=["main.omg"])[0], 42),
            ("cross-unit-const-field-only-demand", cross_pkt, 42),
        ],
        neg_cases,
    )


def scalar_cond_result_field_bounds_cases():
    def neg_case(name, src, status, needle):
        pkt, _, _, _ = encode([("app", 1)], [], [(0, src)], 0, b"main", paths=["main.omg"])
        idx = src.index(needle)
        arena_len = int.from_bytes(pkt[32:36], "little")
        arena = pkt[-arena_len:]
        src_start = arena.index(src)
        return (name, pkt, (status, src_start + idx))

    pos_slice = b"""
const STATUS_OK: u8 = 0u8;
const STATUS_MISSING: u8 = 1u8;
const STATUS_READY: u8 = 2u8;
const STATUS_FAIL: u8 = 9u8;

data RejoinRes [copy] {
    status: u8;
    matched_index: u64;
}
data CountRes [copy] {
    count: u64;
    index: u64;
}
data FlagRes [copy] {
    flag: bool;
    index: u64;
}

machine scan_rejoin(
    rows: @[u64],
    target: u64,
    idx: u64,
    found: bool,
    found_idx: u64
) -> RejoinRes
    reaches none
    requires idx <= rows.length
    requires !found || found_idx < rows.length
    ensures result.status != STATUS_OK || result.matched_index < rows.length
    terminates by rows.length - idx
{
    transition idx < rows.length {
        false -> match found {
            true -> RejoinRes { status: STATUS_OK, matched_index: found_idx },
            false -> RejoinRes { status: STATUS_MISSING, matched_index: 0u64 }
        },
        true -> match rows[idx] == target {
            true -> scan_rejoin(rows, target, idx + 1u64, true, idx),
            false -> scan_rejoin(rows, target, idx + 1u64, found, found_idx)
        }
    }
}

machine wrapper_rejoin(rows: @[u64], target: u64) -> RejoinRes
    reaches none
    ensures result.status != STATUS_OK || result.matched_index < rows.length
{
    let r: RejoinRes = scan_rejoin(rows, target, 0u64, false, 0u64);
    match r.status != STATUS_OK {
        true -> r,
        false -> {
            let v: u64 = rows[r.matched_index];
            match v == target {
                true -> r,
                false -> RejoinRes { status: STATUS_MISSING, matched_index: 0u64 }
            }
        }
    }
}

machine find_nonzero_count(rows: @[u64]) -> CountRes
    reaches none
    ensures result.count == 0u64 || result.index < rows.length
{
    match rows.length > 0u64 {
        true -> CountRes { count: 1u64, index: 0u64 },
        false -> CountRes { count: 0u64, index: 0u64 }
    }
}

machine find_ready_status(rows: @[u64]) -> RejoinRes
    reaches none
    ensures result.status != STATUS_READY || result.matched_index < rows.length
{
    match rows.length > 1u64 {
        true -> RejoinRes { status: STATUS_READY, matched_index: 1u64 },
        false -> RejoinRes { status: STATUS_FAIL, matched_index: 0u64 }
    }
}

machine find_flag_ne(rows: @[u64]) -> FlagRes
    reaches none
    ensures result.flag != true || result.index < rows.length
{
    match rows.length > 0u64 {
        true -> FlagRes { flag: true, index: 0u64 },
        false -> FlagRes { flag: false, index: 0u64 }
    }
}

machine main() -> u8 reaches none {
    let rows: [u64; 3] = [10u64, 20u64, 12u64];
    let r1: RejoinRes = wrapper_rejoin(@rows[..], 12u64);
    let v1: u64 = match r1.status != STATUS_OK {
        true -> 0u64,
        false -> rows[r1.matched_index]
    };
    let r2: CountRes = find_nonzero_count(@rows[..]);
    let v2: u64 = match r2.count > 0u64 {
        true -> rows[r2.index],
        false -> 0u64
    };
    let v2b: u64 = match r2.count != 0u64 {
        true -> rows[r2.index],
        false -> 0u64
    };
    let r3: RejoinRes = find_ready_status(@rows[..]);
    let v3: u64 = match r3.status == STATUS_READY {
        true -> rows[r3.matched_index],
        false -> 0u64
    };
    let r4: FlagRes = find_flag_ne(@rows[..]);
    let v4: u64 = match r4.flag {
        true -> rows[r4.index],
        false -> 0u64
    };
    match v1 == 12u64 && v2 == 10u64 && v2b == 10u64 && v3 == 20u64 && v4 == 10u64 {
        true -> 42u8,
        false -> 1u8
    }
}
"""

    pos_param_const = b"""
data Res [copy] {
    status: u8;
    pos: u64;
}

machine bounded_param(limit: u64, ok: bool) -> Res
    reaches none
    ensures result.status != 2u8 || result.pos <= limit
{
    match ok {
        true -> Res { status: 2u8, pos: limit },
        false -> Res { pos: 999u64, .. }
    }
}

machine bounded_const(v: u64) -> Res
    reaches none
    ensures result.status != 0u8 || result.pos < 16u64
{
    match v < 16u64 {
        true -> Res { status: 0u8, pos: v },
        false -> Res { status: 1u8, pos: v }
    }
}

machine main() -> u8 reaches none {
    let a: Res = bounded_param(40u64, true);
    let b: Res = bounded_const(2u64);
    let x: u64 = match a.status == 2u8 {
        true -> a.pos,
        false -> 0u64
    };
    let y: u64 = match b.status == 0u8 {
        true -> b.pos,
        false -> 0u64
    };
    match x == 40u64 && y == 2u64 {
        true -> 42u8,
        false -> 1u8
    }
}
"""

    neg_cases = [
        neg_case(
            "cond-ne-guard-wrong-const-in-literal-refused",
            b"data R [copy] { status: u8; index: u64; }\n"
            b"machine bad(rows: @[u64], extra: u64) -> R reaches none\n"
            b"    ensures result.status != 0u8 || result.index < rows.length\n"
            b"{ R { status: 0u8, index: extra } }\n"
            b"machine main() -> u8 reaches none { 42u8 }",
            2,
            b"ensures result.status != 0u8 || result.index < rows.length",
        ),
        neg_case(
            "cond-eq-guard-wrong-const-in-literal-refused",
            b"data R [copy] { count: u64; index: u64; }\n"
            b"machine bad(rows: @[u64], extra: u64) -> R reaches none\n"
            b"    ensures result.count == 0u64 || result.index < rows.length\n"
            b"{ R { count: 1u64, index: extra } }\n"
            b"machine main() -> u8 reaches none { 42u8 }",
            2,
            b"ensures result.count == 0u64 || result.index < rows.length",
        ),
        neg_case(
            "cond-ne-consumer-wrong-branch-refused",
            b"data R [copy] { status: u8; index: u64; }\n"
            b"machine find(rows: @[u64]) -> R reaches none\n"
            b"    ensures result.status != 0u8 || result.index < rows.length\n"
            b"{ R { status: 1u8, index: 99u64 } }\n"
            b"machine bad(rows: @[u64]) -> u64 reaches none {\n"
            b"    let r: R = find(rows);\n"
            b"    match r.status != 0u8 { true -> rows[r.index], false -> 0u64 }\n"
            b"}\n"
            b"machine main() -> u8 reaches none { 42u8 }",
            2,
            b"rows[r.index]",
        ),
        neg_case(
            "cond-ne-consumer-wrong-const-guard-refused",
            b"data R [copy] { status: u8; index: u64; }\n"
            b"machine find(rows: @[u64]) -> R reaches none\n"
            b"    ensures result.status != 2u8 || result.index < rows.length\n"
            b"{ R { status: 3u8, index: 99u64 } }\n"
            b"machine bad(rows: @[u64]) -> u64 reaches none {\n"
            b"    let r: R = find(rows);\n"
            b"    match r.status == 3u8 { true -> rows[r.index], false -> 0u64 }\n"
            b"}\n"
            b"machine main() -> u8 reaches none { 42u8 }",
            2,
            b"rows[r.index]",
        ),
        neg_case(
            "cond-eq-consumer-wrong-branch-refused",
            b"data R [copy] { count: u64; index: u64; }\n"
            b"machine find(rows: @[u64]) -> R reaches none\n"
            b"    ensures result.count == 0u64 || result.index < rows.length\n"
            b"{ R { count: 0u64, index: 99u64 } }\n"
            b"machine bad(rows: @[u64]) -> u64 reaches none {\n"
            b"    let r: R = find(rows);\n"
            b"    match r.count == 0u64 { true -> rows[r.index], false -> 0u64 }\n"
            b"}\n"
            b"machine main() -> u8 reaches none { 42u8 }",
            2,
            b"rows[r.index]",
        ),
        neg_case(
            "cond-eq-consumer-wrong-const-refused",
            b"data R [copy] { count: u64; index: u64; }\n"
            b"machine find(rows: @[u64]) -> R reaches none\n"
            b"    ensures result.count == 2u64 || result.index < rows.length\n"
            b"{ R { count: 2u64, index: 99u64 } }\n"
            b"machine bad(rows: @[u64]) -> u64 reaches none {\n"
            b"    let r: R = find(rows);\n"
            b"    match r.count != 3u64 { true -> rows[r.index], false -> 0u64 }\n"
            b"}\n"
            b"machine main() -> u8 reaches none { 42u8 }",
            2,
            b"rows[r.index]",
        ),
        neg_case(
            "cond-ne-call-mismatch-guard-const-refused",
            b"data R [copy] { status: u8; index: u64; }\n"
            b"machine find(rows: @[u64]) -> R reaches none\n"
            b"    ensures result.status != 1u8 || result.index < rows.length\n"
            b"{ R { status: 0u8, index: 99u64 } }\n"
            b"machine bad(rows: @[u64]) -> R reaches none\n"
            b"    ensures result.status != 0u8 || result.index < rows.length\n"
            b"{ find(rows) }\n"
            b"machine main() -> u8 reaches none { 42u8 }",
            2,
            b"ensures result.status != 0u8 || result.index < rows.length",
        ),
        neg_case(
            "cond-ne-call-mismatch-op-refused",
            b"data R [copy] { status: u8; index: u64; }\n"
            b"machine find(rows: @[u64]) -> R reaches none\n"
            b"    ensures result.status == 0u8 || result.index < rows.length\n"
            b"{ R { status: 0u8, index: 99u64 } }\n"
            b"machine bad(rows: @[u64]) -> R reaches none\n"
            b"    ensures result.status != 0u8 || result.index < rows.length\n"
            b"{ find(rows) }\n"
            b"machine main() -> u8 reaches none { 42u8 }",
            2,
            b"ensures result.status != 0u8 || result.index < rows.length",
        ),
        neg_case(
            "cond-ne-omitted-zero-not-ne-zero-refused",
            b"data R [copy] { status: u8; index: u64; }\n"
            b"machine bad(rows: @[u64], extra: u64) -> R reaches none\n"
            b"    ensures result.status != 0u8 || result.index < rows.length\n"
            b"{ R { index: extra, .. } }\n"
            b"machine main() -> u8 reaches none { 42u8 }",
            2,
            b"ensures result.status != 0u8 || result.index < rows.length",
        ),
        neg_case(
            "cond-bool-ne-wrong-branch-refused",
            b"data R [copy] { flag: bool; index: u64; }\n"
            b"machine find(rows: @[u64]) -> R reaches none\n"
            b"    ensures result.flag != true || result.index < rows.length\n"
            b"{ R { flag: false, index: 99u64 } }\n"
            b"machine bad(rows: @[u64]) -> u64 reaches none {\n"
            b"    let r: R = find(rows);\n"
            b"    match !r.flag { true -> rows[r.index], false -> 0u64 }\n"
            b"}\n"
            b"machine main() -> u8 reaches none { 42u8 }",
            2,
            b"rows[r.index]",
        ),
    ]

    return (
        [
            ("scalar-cond-result-field-ne-and-eq-slice-bounds",
             encode([("app", 1)], [], [(0, pos_slice)], 0, b"main", paths=["main.omg"])[0], 42),
            ("scalar-cond-result-field-param-and-const-bounds",
             encode([("app", 1)], [], [(0, pos_param_const)], 0, b"main", paths=["main.omg"])[0], 42),
        ],
        neg_cases,
    )


def scalar_cond_entry_signed_div_sub_order_and_guarded_upper_cases():
    def neg_case(name, src, status, needle):
        pkt, _, _, rows = encode([("app", 1)], [], [(0, src)], 0, b"main", paths=["main.omg"])
        return (name, pkt, (status, rows[0][1] + src.index(needle)))

    pos_cond_entry = rb"""
const STATUS_OK: u8 = 2u8;

data Scan [copy] {
    count: u64;
    index: u64;
}

machine find_unique_loop(
    rows: @[u64],
    target: u64,
    pos: u64,
    found_count: u64,
    found_index: u64
) -> Scan
    requires pos <= rows.length
    requires found_count <= 2u64
    requires found_count == 0u64 || found_index < rows.length
    ensures result.count == 0u64 || result.index < rows.length
    terminates by rows.length - pos
{
    match pos == rows.length {
        true -> Scan { count: found_count, index: found_index },
        false ->
            match rows[pos] == target {
                false -> find_unique_loop(rows, target, pos + 1u64, found_count, found_index),
                true ->
                    match found_count == 0u64 {
                        true -> find_unique_loop(rows, target, pos + 1u64, 1u64, pos),
                        false -> Scan { count: 2u64, index: found_index }
                    }
            }
    }
}

machine read_when_ok(rows: @[u64], status: u8, idx: u64) -> u64
    requires status != STATUS_OK || idx < rows.length
{
    match status == STATUS_OK {
        true -> rows[idx],
        false -> 0u64
    }
}

machine forward_when_not_ok(rows: @[u64], status: u8, idx: u64) -> u64 {
    match status != STATUS_OK {
        true -> read_when_ok(rows, status, idx),
        false -> 0u64
    }
}

machine scalar_bound_cond(tag: u32, a: u64, b: u64) -> u64
    requires tag == 0u32 || a <= b
{
    match tag != 0u32 {
        true -> b - a,
        false -> 0u64
    }
}

machine main() -> u8 reaches none {
    let rows: [u64; 4] = [10u64, 20u64, 30u64, 40u64];
    let s1: Scan = find_unique_loop(@rows[..], 30u64, 0u64, 0u64, 99u64);
    let v1: u64 = match s1.count != 0u64 {
        true -> rows[s1.index],
        false -> 0u64
    };
    let v2: u64 = read_when_ok(@rows[..], STATUS_OK, 1u64);
    let v3: u64 = read_when_ok(@rows[..], 0u8, 999u64);
    let v4: u64 = forward_when_not_ok(@rows[..], 1u8, 999u64);
    let v5: u64 = scalar_bound_cond(1u32, 7u64, 12u64);
    let v6: u64 = scalar_bound_cond(0u32, 99u64, 1u64);
    match v1 == 30u64 && v2 == 20u64 && v3 == 0u64 && v4 == 0u64 && v5 == 5u64 && v6 == 0u64 {
        true -> 42u8,
        false -> 1u8
    }
}
"""

    pos_div_sub_upper = rb"""
machine bytes_eq_loop(a: @[u8], b: @[u8], i: u64) -> bool
    requires i <= a.length && i <= b.length
    terminates by a.length - i
{
    transition a.length != b.length {
        true -> false,
        false -> {
            transition i == a.length {
                true -> true,
                false -> {
                    transition a[i] != b[i] {
                        true -> false,
                        false -> bytes_eq_loop(a, b, i + 1u64)
                    }
                }
            }
        }
    }
}

machine walk_sorted(entries: @[u64], count: u64, idx: u64) -> bool
    requires count <= entries.length
    requires count >= 2u64
    requires idx <= count - 1u64
    terminates by count - idx
{
    transition idx < count - 1u64 {
        false -> true,
        true -> {
            match entries[idx] < entries[idx + 1u64] {
                true -> walk_sorted(entries, count, idx + 1u64),
                false -> false
            }
        }
    }
}

machine need_lt(a: u64, b: u64) -> u64
    requires a < b
{
    a
}

machine step_from_sub2(idx: u64, count: u64) -> u64
    requires count >= 2u64
{
    transition idx <= count - 2u64 {
        true -> need_lt(idx + 1u64, count),
        false -> 0u64
    }
}

machine bit_length_nonneg_loop(v: i64, acc: u64) -> u64
    requires v >= 0i64 && acc <= 63u64
    ensures result <= 63u64
    terminates by 63u64 - acc
{
    transition v == 0i64 || acc >= 63u64 {
        true -> acc,
        false -> bit_length_nonneg_loop(v / 2i64, acc + 1u64)
    }
}

machine need_range(x: i64) -> i64
    requires x >= 5i64 && x <= 10i64
{
    x
}

machine need_mod_nonneg(x: i64) -> i64
    requires x >= 0i64 && x <= 7i64
{
    x
}

machine need_mod_signed(x: i64) -> i64
    requires x >= -7i64 && x <= 7i64
{
    x
}

machine check_signed_div_mod(a: i64, b: i64) -> bool
    requires a >= 10i64 && a <= 20i64
{
    let q: i64 = need_range(a / 2i64);
    let r1: i64 = need_mod_nonneg(a % 8i64);
    let r2: i64 = need_mod_signed(b % 8i64);
    q == 7i64 && r1 == 7i64 && r2 == -3i64
}

machine main() -> u8 reaches none {
    let x: [u8; 3] = [1u8, 2u8, 3u8];
    let y: [u8; 3] = [1u8, 2u8, 3u8];
    let e: [u64; 3] = [10u64, 20u64, 30u64];
    let eq_ok: bool = bytes_eq_loop(@x[..], @y[..], 0u64);
    let sorted_ok: bool = walk_sorted(@e[..], 3u64, 0u64);
    let step_ok: u64 = step_from_sub2(1u64, 3u64);
    let bl: u64 = bit_length_nonneg_loop(13i64, 0u64);
    let dm: bool = check_signed_div_mod(15i64, -11i64);
    match eq_ok && sorted_ok && step_ok == 2u64 && bl == 4u64 && dm {
        true -> 42u8,
        false -> 1u8
    }
}
"""

    neg_cases = [
        neg_case(
            "scalar-cond-entry-wrong-const-refused",
            b"machine f(rows: @[u64], count: u64, idx: u64) -> u64\n"
            b"    requires count == 0u64 || idx < rows.length\n"
            b"{ 0u64 }\n"
            b"machine bad(rows: @[u64], idx: u64) -> u64 { f(rows, 1u64, idx) }\n"
            b"machine main() -> u8 reaches none { 42u8 }",
            2,
            b"f(rows, 1u64, idx)",
        ),
        neg_case(
            "scalar-cond-entry-unguarded-index-refused",
            b"machine bad(rows: @[u64], count: u64, idx: u64) -> u64\n"
            b"    requires count == 0u64 || idx < rows.length\n"
            b"{ rows[idx] }\n"
            b"machine main() -> u8 reaches none { 42u8 }",
            2,
            b"rows[idx]",
        ),
        neg_case(
            "scalar-cond-entry-wrong-branch-index-refused",
            b"machine bad(rows: @[u64], count: u64, idx: u64) -> u64\n"
            b"    requires count == 0u64 || idx < rows.length\n"
            b"{\n"
            b"    match count == 0u64 { true -> rows[idx], false -> 0u64 }\n"
            b"}\n"
            b"machine main() -> u8 reaches none { 42u8 }",
            2,
            b"rows[idx]",
        ),
        neg_case(
            "scalar-cond-entry-ne-wrong-const-refused",
            b"machine f(rows: @[u64], status: u8, idx: u64) -> u64\n"
            b"    requires status != 2u8 || idx < rows.length\n"
            b"{ 0u64 }\n"
            b"machine bad(rows: @[u64], idx: u64) -> u64 { f(rows, 2u8, idx) }\n"
            b"machine main() -> u8 reaches none { 42u8 }",
            2,
            b"f(rows, 2u8, idx)",
        ),
        neg_case(
            "scalar-cond-entry-ne-wrong-branch-refused",
            b"machine bad(rows: @[u64], status: u8, idx: u64) -> u64\n"
            b"    requires status != 2u8 || idx < rows.length\n"
            b"{\n"
            b"    match status == 1u8 { true -> rows[idx], false -> 0u64 }\n"
            b"}\n"
            b"machine main() -> u8 reaches none { 42u8 }",
            2,
            b"rows[idx]",
        ),
        neg_case(
            "scalar-cond-entry-exit-mismatch-refused",
            b"data Scan [copy] { count: u64; index: u64; }\n"
            b"machine bad(rows: @[u64], count: u64, idx: u64) -> Scan\n"
            b"    requires count == 0u64 || idx < rows.length\n"
            b"    ensures result.count == 1u64 || result.index < rows.length\n"
            b"{ Scan { count: count, index: idx } }\n"
            b"machine main() -> u8 reaches none { 42u8 }",
            2,
            b"ensures result.count == 1u64 || result.index < rows.length",
        ),
        neg_case(
            "guarded-upper-missing-len-eq-refused",
            b"machine bad(a: @[u8], b: @[u8], i: u64) -> bool\n"
            b"    requires i <= a.length && i <= b.length\n"
            b"{\n"
            b"    transition i == a.length {\n"
            b"        true -> true,\n"
            b"        false -> a[i] != b[i]\n"
            b"    }\n"
            b"}\n"
            b"machine main() -> u8 reaches none { 42u8 }",
            2,
            b"b[i]",
        ),
        neg_case(
            "guarded-upper-wrong-len-dir-refused",
            b"machine bad(a: @[u8], b: @[u8], i: u64) -> bool\n"
            b"    requires i <= a.length && i <= b.length\n"
            b"{\n"
            b"    transition b.length <= a.length {\n"
            b"        false -> false,\n"
            b"        true -> {\n"
            b"            transition i == a.length {\n"
            b"                true -> true,\n"
            b"                false -> a[i] != b[i]\n"
            b"            }\n"
            b"        }\n"
            b"    }\n"
            b"}\n"
            b"machine main() -> u8 reaches none { 42u8 }",
            2,
            b"b[i]",
        ),
        neg_case(
            "signed-div-neg-dividend-refused",
            b"machine need_nonneg(x: i64) -> i64 requires x >= 0i64 { x }\n"
            b"machine bad(v: i64) -> i64 { need_nonneg(v / 2i64) }\n"
            b"machine main() -> u8 reaches none { 42u8 }",
            2,
            b"need_nonneg(v / 2i64)",
        ),
        neg_case(
            "signed-div-too-tight-min-refused",
            b"machine need_ge5(x: i64) -> i64 requires x >= 5i64 { x }\n"
            b"machine bad(v: i64) -> i64 requires v >= 9i64 { need_ge5(v / 2i64) }\n"
            b"machine main() -> u8 reaches none { 42u8 }",
            2,
            b"need_ge5(v / 2i64)",
        ),
        neg_case(
            "signed-mod-neg-dividend-nonneg-refused",
            b"machine need_nonneg(x: i64) -> i64 requires x >= 0i64 { x }\n"
            b"machine bad(v: i64) -> i64 { need_nonneg(v % 8i64) }\n"
            b"machine main() -> u8 reaches none { 42u8 }",
            2,
            b"need_nonneg(v % 8i64)",
        ),
        neg_case(
            "shifted-sub-inclusive-guard-refused",
            b"machine need_lt(a: u64, b: u64) -> u64 requires a < b { a }\n"
            b"machine bad(idx: u64, count: u64) -> u64 requires count >= 2u64, idx < count {\n"
            b"    transition idx <= count - 1u64 { true -> need_lt(idx + 1u64, count), false -> 0u64 }\n"
            b"}\n"
            b"machine main() -> u8 reaches none { 42u8 }",
            2,
            b"need_lt(idx + 1u64, count)",
        ),
        neg_case(
            "shifted-sub-overstep-plus2-refused",
            b"machine need_lt(a: u64, b: u64) -> u64 requires a < b { a }\n"
            b"machine bad(idx: u64, count: u64) -> u64 requires count >= 2u64, idx <= 100u64 {\n"
            b"    transition idx < count - 1u64 { true -> need_lt(idx + 2u64, count), false -> 0u64 }\n"
            b"}\n"
            b"machine main() -> u8 reaches none { 42u8 }",
            2,
            b"need_lt(idx + 2u64, count)",
        ),
    ]

    return (
        [
            ("scalar-cond-entry-bounds-and-exit-propagation",
             encode([("app", 1)], [], [(0, pos_cond_entry)], 0, b"main", paths=["main.omg"])[0], 42),
            ("guarded-upper-signed-div-mod-and-shifted-sub-order",
             encode([("app", 1)], [], [(0, pos_div_sub_upper)], 0, b"main", paths=["main.omg"])[0], 42),
        ],
        neg_cases,
    )


def policy_binary_guarded_local_return_cast_rank_and_projected_local_cases():
    def neg_case(name, src, status, needle):
        pkt, _, _, rows = encode([("app", 1)], [], [(0, src)], 0, b"main", paths=["main.omg"])
        return (name, pkt, (status, rows[0][1] + src.index(needle)))

    pos_policy_and_return = rb"""
data CaseRow [copy] {
    field_start: u64;
}

data Update [copy] {
    accepted: bool;
    next_count: u64;
}

machine read_pair_wrapping(fields: @[u64], row: CaseRow) -> u64 {
    match row.field_start < fields.length && row.field_start +% 1u64 < fields.length {
        false -> 0u64,
        true -> {
            let a: u64 = fields[row.field_start];
            let b: u64 = fields[row.field_start +% 1u64];
            match a <= 1000u64 && b <= 1000u64 {
                true -> a + b,
                false -> 0u64
            }
        }
    }
}

machine read_saturating(fields: @[u64], start: u64) -> u64 {
    match start +| 1u64 < fields.length {
        false -> 0u64,
        true -> fields[start +| 1u64]
    }
}

machine measure_plan(n: u64) -> Update {
    Update { accepted: true, next_count: n }
}

machine merge_guarded_local(dst: @mutable [u64], count: u64, next: u64) -> Update
    requires count <= dst.length
    ensures result.next_count <= dst.length
{
    let plan: Update = measure_plan(next);
    transition !plan.accepted || plan.next_count > dst.length {
        true -> Update { accepted: false, next_count: count },
        false -> {
            match plan.next_count > 0u64 {
                true -> { dst[0u64] = plan.next_count; },
                false -> {}
            };
            plan
        }
    }
}

machine main() -> u8 reaches none {
    let fields: [u64; 3] = [10u64, 25u64, 50u64];
    mutable dst: [u64; 4] = [0u64, 0u64, 0u64, 0u64];
    let p: u64 = read_pair_wrapping(@fields[..], CaseRow { field_start: 1u64 });
    let s: u64 = read_saturating(@fields[..], 1u64);
    let u1: Update = merge_guarded_local(@mutable dst[..], 1u64, 3u64);
    let u2: Update = merge_guarded_local(@mutable dst[..], 1u64, 9u64);
    match p == 75u64 && s == 50u64 && u1.accepted && u1.next_count == 3u64 && !u2.accepted && u2.next_count == 1u64 {
        true -> 42u8,
        false -> 1u8
    }
}
"""

    pos_cast_rank_and_proj = rb"""
data Node [copy] {
    origin: u32;
    has_origin: bool;
}

data ActionRow [copy] {
    place: u64;
    kind: u8;
}

machine chase_origin(nodes: @[Node], idx: u32) -> u32
    requires (idx as u64) < nodes.length
    terminates by idx as u64
{
    let cur: u64 = idx as u64;
    let node: Node = nodes[idx as u64];
    match !node.has_origin {
        true -> idx,
        false -> {
            let orig: u64 = node.origin as u64;
            transition orig < nodes.length && orig < cur {
                true -> chase_origin(nodes, node.origin),
                false -> idx
            }
        }
    }
}

machine shift_and_index_projected(actions: @[ActionRow], places: @[u64], index: u64) -> u64
    requires index < actions.length
{
    transition {
        actions[index].place >= places.length -> 0u64,
        actions[index].place >= 64u64 -> 0u64,
        _ -> {
            let action: ActionRow = actions[index];
            let mask: u64 = 1u64 << action.place;
            let val: u64 = places[action.place];
            match mask <= 1000u64 && val <= 1000u64 {
                true -> mask + val,
                false -> 0u64
            }
        }
    }
}

machine main() -> u8 reaches none {
    let nodes: [Node; 3] = [
        Node { origin: 0u32, has_origin: false },
        Node { origin: 0u32, has_origin: true },
        Node { origin: 1u32, has_origin: true }
    ];
    let actions: [ActionRow; 2] = [
        ActionRow { place: 3u64, kind: 1u8 },
        ActionRow { place: 1u64, kind: 2u8 }
    ];
    let places: [u64; 4] = [10u64, 20u64, 30u64, 40u64];
    let root_id: u32 = chase_origin(@nodes[..], 2u32);
    let r: u64 = shift_and_index_projected(@actions[..], @places[..], 0u64);
    match root_id == 0u32 && r == 48u64 {
        true -> 42u8,
        false -> 1u8
    }
}
"""

    neg_cases = [
        neg_case(
            "policy-binary-wrap-vs-sat-mismatch-refused",
            b"machine bad(fields: @[u64], start: u64) -> u64 {\n"
            b"    match start +| 1u64 < fields.length { false -> 0u64, true -> fields[start +% 1u64] }\n"
            b"}\n"
            b"machine main() -> u8 reaches none { 42u8 }",
            2,
            b"fields[start +% 1u64]",
        ),
        neg_case(
            "policy-binary-wrap-vs-exact-mismatch-refused",
            b"machine bad(fields: @[u64], start: u64) -> u64 requires start < 100u64 {\n"
            b"    match start +% 1u64 < fields.length { false -> 0u64, true -> fields[start + 1u64] }\n"
            b"}\n"
            b"machine main() -> u8 reaches none { 42u8 }",
            2,
            b"fields[start + 1u64]",
        ),
        neg_case(
            "policy-binary-wrong-const-refused",
            b"machine bad(fields: @[u64], start: u64) -> u64 {\n"
            b"    match start +% 1u64 < fields.length { false -> 0u64, true -> fields[start +% 2u64] }\n"
            b"}\n"
            b"machine main() -> u8 reaches none { 42u8 }",
            2,
            b"fields[start +% 2u64]",
        ),
        neg_case(
            "guarded-local-return-unguarded-refused",
            b"data U [copy] { next_count: u64; }\n"
            b"machine make_u(n: u64) -> U { U { next_count: n } }\n"
            b"machine bad(dst: @[u64], n: u64) -> U ensures result.next_count <= dst.length {\n"
            b"    let plan: U = make_u(n);\n"
            b"    plan\n"
            b"}\n"
            b"machine main() -> u8 reaches none { 42u8 }",
            2,
            b"ensures result.next_count <= dst.length",
        ),
        neg_case(
            "guarded-local-return-wrong-branch-refused",
            b"data U [copy] { next_count: u64; }\n"
            b"machine make_u(n: u64) -> U { U { next_count: n } }\n"
            b"machine bad(dst: @[u64], n: u64) -> U ensures result.next_count <= dst.length {\n"
            b"    let plan: U = make_u(n);\n"
            b"    transition plan.next_count > dst.length { true -> plan, false -> U { next_count: 0u64 } }\n"
            b"}\n"
            b"machine main() -> u8 reaches none { 42u8 }",
            2,
            b"ensures result.next_count <= dst.length",
        ),
        neg_case(
            "cast-rank-narrowing-cast-refused",
            b"machine bad(idx: u32) -> u32 terminates by idx as u16 { idx }\n"
            b"machine main() -> u8 reaches none { 42u8 }",
            2,
            b"terminates by idx as u16",
        ),
        neg_case(
            "cast-rank-signed-target-refused",
            b"machine bad(idx: u32) -> u32 terminates by idx as i64 { idx }\n"
            b"machine main() -> u8 reaches none { 42u8 }",
            2,
            b"terminates by idx as i64",
        ),
        neg_case(
            "cast-rank-non-decreasing-refused",
            b"data Node [copy] { origin: u32; }\n"
            b"machine bad(nodes: @[Node], idx: u32) -> u32\n"
            b"    requires (idx as u64) < nodes.length\n"
            b"    terminates by idx as u64\n"
            b"{\n"
            b"    let cur: u64 = idx as u64;\n"
            b"    let node: Node = nodes[idx as u64];\n"
            b"    let orig: u64 = node.origin as u64;\n"
            b"    transition orig < nodes.length && orig <= cur { true -> bad(nodes, node.origin), false -> idx }\n"
            b"}\n"
            b"machine main() -> u8 reaches none { 42u8 }",
            2,
            b"bad(nodes, node.origin)",
        ),
        neg_case(
            "cast-rank-mut-cur-alias-refused",
            b"data Node [copy] { origin: u32; }\n"
            b"machine bad(nodes: @[Node], idx: u32) -> u32\n"
            b"    requires (idx as u64) < nodes.length\n"
            b"    terminates by idx as u64\n"
            b"{\n"
            b"    mutable cur: u64 = idx as u64;\n"
            b"    let node: Node = nodes[idx as u64];\n"
            b"    let orig: u64 = node.origin as u64;\n"
            b"    transition orig < nodes.length && orig < cur { true -> bad(nodes, node.origin), false -> idx }\n"
            b"}\n"
            b"machine main() -> u8 reaches none { 42u8 }",
            2,
            b"bad(nodes, node.origin)",
        ),
        neg_case(
            "projected-local-mut-slice-refused",
            b"data Row [copy] { place: u64; }\n"
            b"machine bad(actions: @mutable [Row], index: u64) -> u64 requires index < actions.length {\n"
            b"    transition actions[index].place >= 64u64 {\n"
            b"        true -> 0u64,\n"
            b"        false -> { let action: Row = actions[index]; 1u64 << action.place }\n"
            b"    }\n"
            b"}\n"
            b"machine main() -> u8 reaches none { 42u8 }",
            2,
            b"<< action.place",
        ),
        neg_case(
            "projected-local-mut-local-refused",
            b"data Row [copy] { place: u64; }\n"
            b"machine bad(actions: @[Row], index: u64) -> u64 requires index < actions.length {\n"
            b"    transition actions[index].place >= 64u64 {\n"
            b"        true -> 0u64,\n"
            b"        false -> { mutable action: Row = actions[index]; 1u64 << action.place }\n"
            b"    }\n"
            b"}\n"
            b"machine main() -> u8 reaches none { 42u8 }",
            2,
            b"<< action.place",
        ),
        neg_case(
            "projected-local-wrong-field-refused",
            b"data Row [copy] { place: u64; other: u64; }\n"
            b"machine bad(actions: @[Row], index: u64) -> u64 requires index < actions.length {\n"
            b"    transition actions[index].other >= 64u64 {\n"
            b"        true -> 0u64,\n"
            b"        false -> { let action: Row = actions[index]; 1u64 << action.place }\n"
            b"    }\n"
            b"}\n"
            b"machine main() -> u8 reaches none { 42u8 }",
            2,
            b"<< action.place",
        ),
        neg_case(
            "projected-local-wrong-index-refused",
            b"data Row [copy] { place: u64; }\n"
            b"machine bad(actions: @[Row], i: u64, j: u64) -> u64 requires i < actions.length, j < actions.length {\n"
            b"    transition actions[j].place >= 64u64 {\n"
            b"        true -> 0u64,\n"
            b"        false -> { let action: Row = actions[i]; 1u64 << action.place }\n"
            b"    }\n"
            b"}\n"
            b"machine main() -> u8 reaches none { 42u8 }",
            2,
            b"<< action.place",
        ),
    ]

    return (
        [
            ("policy-binary-guard-and-guarded-local-struct-return",
             encode([("app", 1)], [], [(0, pos_policy_and_return)], 0, b"main", paths=["main.omg"])[0], 42),
            ("cast-widened-rank-and-projected-local-slice-alias",
             encode([("app", 1)], [], [(0, pos_cast_rank_and_proj)], 0, b"main", paths=["main.omg"])[0], 42),
        ],
        neg_cases,
    )


def local_max_cast_slice_sum_cap_and_match_bool_cases():
    def neg_case(name, src, status, needle):
        pkt, _, _, rows = encode([("app", 1)], [], [(0, src)], 0, b"main", paths=["main.omg"])
        return (name, pkt, (status, rows[0][1] + src.index(needle)))

    pos_max_and_cast = rb"""
data Node [copy] { valid: bool; has_origin: bool; origin_index: u32; value: u8; }

machine checked_add_u32(left: u32, right: u32) -> u32 reaches none {
    let max_u32: u32 = 4294967295u32;
    match left <= max_u32 - right {
        true -> left + right,
        false -> max_u32
    }
}

machine walk_origin(nodes: @[Node], symbol_index: u32) -> u8
    reaches none
    requires (symbol_index as u64) < nodes.length
    terminates by symbol_index as u64
{
    let cur: u64 = symbol_index as u64;
    let node: Node = nodes[cur];
    match !node.valid || !node.has_origin {
        true -> node.value,
        false -> {
            let orig: u64 = node.origin_index as u64;
            transition orig < nodes.length && orig < cur {
                true -> walk_origin(nodes, node.origin_index),
                false -> node.value
            }
        }
    }
}

machine main() -> u8 reaches none {
    let a: u32 = checked_add_u32(10u32, 20u32);
    let b: u32 = checked_add_u32(4294967290u32, 100u32);
    let nodes: [Node; 3] = [
        Node { valid: true, has_origin: false, origin_index: 0u32, value: 12u8 },
        Node { valid: true, has_origin: true, origin_index: 0u32, value: 99u8 },
        Node { valid: true, has_origin: true, origin_index: 1u32, value: 77u8 }
    ];
    let v: u8 = walk_origin(@nodes[0..3], 2u32);
    match a == 30u32 && b == 4294967295u32 && v == 12u8 {
        true -> 42u8,
        false -> 1u8
    }
}
"""

    pos_sum_cap_and_match_bool = rb"""
data Buf [copy] { length: u64; bytes: [u8; 32]; }
data Row [copy] { kind: u8; idx: u64; }

machine write_range(buf: @mutable Buf, offset: u64, width: u64) -> u8
    reaches none
    requires width <= 8u64
    requires offset <= 32u64
    requires offset + width <= 32u64
{
    match width > 0u64 {
        true -> {
            buf.bytes[offset] = 7u8;
            1u8
        },
        false -> 0u8
    }
}

machine write_clamped_le(buf: @mutable Buf, offset: u64, width: u64) -> u8 reaches none {
    match width == 1u64 || width == 4u64 || width == 8u64 {
        false -> 0u8,
        true -> {
            let bounded: u64 = match buf.length <= 32u64 {
                true -> buf.length,
                false -> 32u64
            };
            match bounded < width || offset > bounded - width {
                true -> 0u8,
                false -> write_range(buf, offset, width)
            }
        }
    }
}

machine write_clamped_gt(buf: @mutable Buf, offset: u64, width: u64) -> u8 reaches none {
    match width == 4u64 {
        false -> 0u8,
        true -> {
            let bounded: u64 = match buf.length > 32u64 {
                true -> 32u64,
                false -> buf.length
            };
            match bounded < width || offset > bounded - width {
                true -> 0u8,
                false -> write_range(buf, offset, width)
            }
        }
    }
}

machine select_sym(row: Row, a: @[u64], b: @[u64]) -> u64 reaches none {
    let has_sym: bool = match row.kind == 1u8 {
        true -> row.idx < a.length,
        false -> row.idx < b.length
    };
    match has_sym {
        false -> 0u64,
        true -> match row.kind == 1u8 {
            true -> a[row.idx],
            false -> b[row.idx]
        }
    }
}

machine select_both_arms(flag: bool, x: u64, a: @[u64]) -> u64 reaches none {
    let ok: bool = match flag {
        true -> x < a.length && x < 2u64,
        false -> x < a.length && x < 4u64
    };
    match ok {
        true -> a[x],
        false -> 0u64
    }
}

machine main() -> u8 reaches none {
    mutable buf: Buf;
    buf.length = 16u64;
    let w1: u8 = write_clamped_le(@mutable buf, 12u64, 4u64);
    let w2: u8 = write_clamped_gt(@mutable buf, 0u64, 4u64);
    let a: [u64; 2] = [11u64, 22u64];
    let b: [u64; 3] = [33u64, 44u64, 55u64];
    let s1: u64 = select_sym(Row { kind: 1u8, idx: 1u64 }, @a[0..2], @b[0..3]);
    let s2: u64 = select_sym(Row { kind: 2u8, idx: 2u64 }, @a[0..2], @b[0..3]);
    let s3: u64 = select_both_arms(false, 1u64, @a[0..2]);
    match w1 == 1u8 && w2 == 1u8 && buf.bytes[12] == 7u8 && s1 == 22u64 && s2 == 55u64 && s3 == 22u64 {
        true -> 42u8,
        false -> 1u8
    }
}
"""

    neg_cases = [
        neg_case(
            "local-max-mutable-refused",
            b"machine bad(right: u32) -> u32 reaches none {\n"
            b"    mutable max_u32: u32 = 4294967295u32;\n"
            b"    max_u32 - right\n"
            b"}\n"
            b"machine main() -> u8 reaches none { 42u8 }",
            2,
            b"- right",
        ),
        neg_case(
            "local-max-too-small-refused",
            b"machine bad(right: u32) -> u32 reaches none {\n"
            b"    let cap: u32 = 100u32;\n"
            b"    cap - right\n"
            b"}\n"
            b"machine main() -> u8 reaches none { 42u8 }",
            2,
            b"- right",
        ),
        neg_case(
            "cast-slice-alias-mutable-refused",
            b"machine bad(nodes: @[u64], idx: u32) -> u64\n"
            b"    requires (idx as u64) < nodes.length\n"
            b"{\n"
            b"    mutable cur: u64 = idx as u64;\n"
            b"    nodes[cur]\n"
            b"}\n"
            b"machine main() -> u8 reaches none { 42u8 }",
            2,
            b"nodes[cur]",
        ),
        neg_case(
            "cast-slice-alias-non-strict-refused",
            b"machine bad(nodes: @[u64], idx: u32) -> u64\n"
            b"    requires (idx as u64) <= nodes.length\n"
            b"{\n"
            b"    let cur: u64 = idx as u64;\n"
            b"    nodes[cur]\n"
            b"}\n"
            b"machine main() -> u8 reaches none { 42u8 }",
            2,
            b"nodes[cur]",
        ),
        neg_case(
            "cast-slice-alias-signed-refused",
            b"machine bad(nodes: @[u64], idx: i32) -> u64\n"
            b"    requires nodes.length > 0u64\n"
            b"{\n"
            b"    let cur: u64 = idx as u64;\n"
            b"    nodes[cur]\n"
            b"}\n"
            b"machine main() -> u8 reaches none { 42u8 }",
            2,
            b"idx as u64",
        ),
        neg_case(
            "sum-cap-mutable-bounded-refused",
            b"data Buf [copy] { length: u64; }\n"
            b"machine need(off: u64, w: u64) -> u8 requires off + w <= 32u64 { 1u8 }\n"
            b"machine bad(buf: @mutable Buf, off: u64, w: u64) -> u8 {\n"
            b"    mutable bounded: u64 = match buf.length <= 32u64 { true -> buf.length, false -> 32u64 };\n"
            b"    match bounded < w || off > bounded - w { true -> 0u8, false -> need(off, w) }\n"
            b"}\n"
            b"machine main() -> u8 reaches none { 42u8 }",
            2,
            b"need(off, w)",
        ),
        neg_case(
            "sum-cap-unbounded-fallback-refused",
            b"data Buf [copy] { length: u64; }\n"
            b"machine need(off: u64, w: u64) -> u8 requires off + w <= 32u64 { 1u8 }\n"
            b"machine bad(buf: @mutable Buf, off: u64, w: u64) -> u8 {\n"
            b"    let bounded: u64 = match buf.length <= 32u64 { true -> buf.length, false -> 33u64 };\n"
            b"    match bounded < w || off > bounded - w { true -> 0u8, false -> need(off, w) }\n"
            b"}\n"
            b"machine main() -> u8 reaches none { 42u8 }",
            2,
            b"need(off, w)",
        ),
        neg_case(
            "sum-cap-looser-arm-guard-refused",
            b"data Buf [copy] { length: u64; }\n"
            b"machine need(off: u64, w: u64) -> u8 requires off + w <= 32u64 { 1u8 }\n"
            b"machine bad(buf: @mutable Buf, off: u64, w: u64) -> u8 {\n"
            b"    let bounded: u64 = match buf.length <= 40u64 { true -> buf.length, false -> 32u64 };\n"
            b"    match bounded < w || off > bounded - w { true -> 0u8, false -> need(off, w) }\n"
            b"}\n"
            b"machine main() -> u8 reaches none { 42u8 }",
            2,
            b"need(off, w)",
        ),
        neg_case(
            "sum-cap-missing-nonunderflow-refused",
            b"data Buf [copy] { length: u64; }\n"
            b"machine need(off: u64, w: u64) -> u8 requires off + w <= 32u64 { 1u8 }\n"
            b"machine bad(buf: @mutable Buf, off: u64, w: u64) -> u8 {\n"
            b"    let bounded: u64 = match buf.length <= 32u64 { true -> buf.length, false -> 32u64 };\n"
            b"    match off > bounded - w { true -> 0u8, false -> need(off, w) }\n"
            b"}\n"
            b"machine main() -> u8 reaches none { 42u8 }",
            2,
            b"- w",
        ),
        neg_case(
            "match-bool-swapped-branch-refused",
            b"data Row [copy] { kind: u8; idx: u64; }\n"
            b"machine bad(row: Row, a: @[u64], b: @[u64]) -> u64 {\n"
            b"    let has_sym: bool = match row.kind == 1u8 { true -> row.idx < a.length, false -> row.idx < b.length };\n"
            b"    match has_sym {\n"
            b"        false -> 0u64,\n"
            b"        true -> match row.kind == 1u8 { true -> b[row.idx], false -> a[row.idx] }\n"
            b"    }\n"
            b"}\n"
            b"machine main() -> u8 reaches none { 42u8 }",
            2,
            b"b[row.idx]",
        ),
        neg_case(
            "match-bool-different-cond-refused",
            b"data Row [copy] { kind: u8; idx: u64; }\n"
            b"machine bad(row: Row, a: @[u64], b: @[u64]) -> u64 {\n"
            b"    let has_sym: bool = match row.kind == 1u8 { true -> row.idx < a.length, false -> row.idx < b.length };\n"
            b"    match has_sym {\n"
            b"        false -> 0u64,\n"
            b"        true -> match row.kind == 2u8 { true -> a[row.idx], false -> 0u64 }\n"
            b"    }\n"
            b"}\n"
            b"machine main() -> u8 reaches none { 42u8 }",
            2,
            b"a[row.idx]",
        ),
        neg_case(
            "match-bool-mutable-cond-refused",
            b"machine bad(k0: u8, idx: u64, a: @[u64], b: @[u64]) -> u64 {\n"
            b"    mutable k: u8 = k0;\n"
            b"    let has_sym: bool = match k == 1u8 { true -> idx < a.length, false -> idx < b.length };\n"
            b"    match has_sym {\n"
            b"        false -> 0u64,\n"
            b"        true -> match k == 1u8 { true -> a[idx], false -> b[idx] }\n"
            b"    }\n"
            b"}\n"
            b"machine main() -> u8 reaches none { 42u8 }",
            2,
            b"a[idx]",
        ),
        neg_case(
            "match-bool-only-one-arm-implies-refused",
            b"machine bad(flag: bool, x: u64, a: @[u64], b: @[u64]) -> u64 {\n"
            b"    let ok: bool = match flag { true -> x < a.length, false -> x < b.length };\n"
            b"    match ok { true -> a[x], false -> 0u64 }\n"
            b"}\n"
            b"machine main() -> u8 reaches none { 42u8 }",
            2,
            b"a[x]",
        ),
        neg_case(
            "match-bool-negated-guard-refused",
            b"data Row [copy] { kind: u8; idx: u64; }\n"
            b"machine bad(row: Row, a: @[u64], b: @[u64]) -> u64 {\n"
            b"    let has_sym: bool = match row.kind == 1u8 { true -> row.idx < a.length, false -> row.idx < b.length };\n"
            b"    match has_sym {\n"
            b"        false -> 0u64,\n"
            b"        true -> match row.kind != 1u8 { true -> a[row.idx], false -> 0u64 }\n"
            b"    }\n"
            b"}\n"
            b"machine main() -> u8 reaches none { 42u8 }",
            2,
            b"a[row.idx]",
        ),
    ]

    return (
        [
            ("local-max-sub-and-cast-slice-alias",
             encode([("app", 1)], [], [(0, pos_max_and_cast)], 0, b"main", paths=["main.omg"])[0], 42),
            ("bounded-match-sum-cap-and-general-match-bool",
             encode([("app", 1)], [], [(0, pos_sum_cap_and_match_bool)], 0, b"main", paths=["main.omg"])[0], 42),
        ],
        neg_cases,
    )


def scalar_sentinel_ensures_offset_upper_and_weighted_triple_rank_cases():
    def neg_case(name, src, status, needle):
        pkt, _, _, rows = encode([("app", 1)], [], [(0, src)], 0, b"main", paths=["main.omg"])
        return (name, pkt, (status, rows[0][1] + src.index(needle)))

    pos_sentinel_and_offset = rb"""
const MAX_ROWS: u64 = 64u64;
const EMPTY_SLOT: u64 = 18446744073709551615u64;

machine find_step(xs: @[u64], pos: u64, count: u64, needle: u64) -> u64
    reaches none
    requires count <= MAX_ROWS
    requires count <= xs.length
    requires pos <= count
    ensures result <= MAX_ROWS || result == EMPTY_SLOT
    terminates by count - pos
{
    transition pos == count {
        true -> EMPTY_SLOT,
        false -> match xs[pos] == needle {
            true -> pos,
            false -> find_step(xs, pos + 1u64, count, needle)
        }
    }
}

machine find_wrapper(xs: @[u64], count: u64, needle: u64) -> u64
    reaches none
    requires count <= MAX_ROWS
    requires count <= xs.length
    ensures result == EMPTY_SLOT || result <= MAX_ROWS
{
    find_step(xs, 0u64, count, needle)
}

machine align_up_16(value: u64) -> u64
    reaches none
    requires value <= 1000u64
    ensures result >= value && result <= value + 16u64
{
    let rem: u64 = value % 16u64;
    match rem == 0u64 {
        true -> value,
        false -> value + (16u64 - rem)
    }
}

machine strict_bump(value: u64) -> u64
    reaches none
    requires value <= 1000u64
    ensures result < value + 16u64
{
    value + 15u64
}

machine need_le_wide(n: u64) -> u64
    reaches none
    requires n <= 2147483764u64
{
    n
}

machine main() -> u8 reaches none {
    let arr: [u64; 4] = [10u64, 20u64, 30u64, 40u64];
    let p1: u64 = find_wrapper(@arr[0..4], 4u64, 30u64);
    let p2: u64 = find_wrapper(@arr[0..4], 4u64, 99u64);
    let checked: u64 = match p1 == EMPTY_SLOT {
        true -> 0u64,
        false -> p1 + 1u64
    };
    let a1: u64 = need_le_wide(align_up_16(100u64));
    let a2: u64 = align_up_16(32u64);
    let sb: u64 = strict_bump(10u64);
    match checked == 3u64 && p2 == EMPTY_SLOT && a1 == 112u64 && a2 == 32u64 && sb == 25u64 {
        true -> 42u8,
        false -> 1u8
    }
}
"""

    pos_weighted_triple = rb"""
machine walk_triple(rem: u64, top: u64, has_cur: u64, acc: u64) -> u64
    reaches none
    requires rem <= 128u64 && top <= 128u64 && has_cur <= 1u64 && acc <= 1000u64
    terminates by 258u64 * rem + 2u64 * top + has_cur
{
    match has_cur == 0u64 {
        true -> match top == 0u64 {
            true -> acc,
            false -> walk_triple(rem, top - 1u64, 1u64, acc)
        },
        false -> match rem == 0u64 {
            true -> walk_triple(rem, top, 0u64, acc),
            false -> match acc < 1000u64 {
                true -> walk_triple(rem - 1u64, 2u64, 1u64, acc + 1u64),
                false -> acc
            }
        }
    }
}

machine main() -> u8 reaches none {
    let total: u64 = walk_triple(3u64, 1u64, 0u64, 0u64);
    match total == 3u64 {
        true -> 42u8,
        false -> 1u8
    }
}
"""

    neg_cases = [
        neg_case(
            "sentinel-ensures-wrong-sentinel-refused",
            b"machine bad() -> u64 ensures result <= 64u64 || result == 18446744073709551615u64 {\n"
            b"    18446744073709551614u64\n"
            b"}\n"
            b"machine main() -> u8 reaches none { 42u8 }",
            2,
            b"ensures result <= 64u64",
        ),
        neg_case(
            "sentinel-ensures-exceeds-cap-refused",
            b"machine bad() -> u64 ensures result <= 64u64 || result == 18446744073709551615u64 {\n"
            b"    65u64\n"
            b"}\n"
            b"machine main() -> u8 reaches none { 42u8 }",
            2,
            b"ensures result <= 64u64",
        ),
        neg_case(
            "sentinel-ensures-caller-mismatch-sentinel-refused",
            b"machine inner() -> u64 ensures result <= 64u64 || result == 999u64 { 999u64 }\n"
            b"machine bad() -> u64 ensures result <= 64u64 || result == 1000u64 { inner() }\n"
            b"machine main() -> u8 reaches none { 42u8 }",
            2,
            b"ensures result <= 64u64 || result == 1000u64",
        ),
        neg_case(
            "sentinel-ensures-caller-unguarded-use-refused",
            b"machine inner() -> u64 ensures result <= 64u64 || result == 18446744073709551615u64 { 0u64 }\n"
            b"machine bad() -> u64 { let p: u64 = inner(); p + 1u64 }\n"
            b"machine main() -> u8 reaches none { 42u8 }",
            2,
            b"+ 1u64",
        ),
        neg_case(
            "offset-upper-overflowing-param-refused",
            b"machine bad(value: u64) -> u64 ensures result <= value + 16u64 {\n"
            b"    value\n"
            b"}\n"
            b"machine main() -> u8 reaches none { 42u8 }",
            2,
            b"ensures result <= value + 16u64",
        ),
        neg_case(
            "offset-upper-exceeds-delta-refused",
            b"machine bad(value: u64) -> u64\n"
            b"    requires value <= 1000u64\n"
            b"    ensures result <= value + 16u64\n"
            b"{\n"
            b"    value + 17u64\n"
            b"}\n"
            b"machine main() -> u8 reaches none { 42u8 }",
            2,
            b"ensures result <= value + 16u64",
        ),
        neg_case(
            "offset-upper-strict-equal-refused",
            b"machine bad(value: u64) -> u64\n"
            b"    requires value <= 1000u64\n"
            b"    ensures result < value + 16u64\n"
            b"{\n"
            b"    value + 16u64\n"
            b"}\n"
            b"machine main() -> u8 reaches none { 42u8 }",
            2,
            b"ensures result < value + 16u64",
        ),
        neg_case(
            "offset-upper-caller-over-cap-refused",
            b"machine bump(v: u64) -> u64 requires v <= 2147483749u64 ensures result <= v + 16u64 { v + 16u64 }\n"
            b"machine need(n: u64) -> u64 requires n <= 2147483764u64 { n }\n"
            b"machine bad(x: u64) -> u64 requires x <= 2147483749u64 { need(bump(x)) }\n"
            b"machine main() -> u8 reaches none { 42u8 }",
            2,
            b"need(bump(x))",
        ),
        neg_case(
            "weighted-triple-b-weight-too-small-for-c-refused",
            b"machine bad(rem: u64, top: u64, has_cur: u64) -> u64\n"
            b"    requires rem <= 128u64 && top <= 128u64 && has_cur <= 2u64\n"
            b"    terminates by 259u64 * rem + 2u64 * top + has_cur\n"
            b"{\n"
            b"    match top == 0u64 { true -> 0u64, false -> bad(rem, top - 1u64, 2u64) }\n"
            b"}\n"
            b"machine main() -> u8 reaches none { 42u8 }",
            2,
            b"bad(rem, top - 1u64, 2u64)",
        ),
        neg_case(
            "weighted-triple-a-weight-too-small-refused",
            b"machine bad(rem: u64, top: u64, has_cur: u64) -> u64\n"
            b"    requires rem <= 128u64 && top <= 128u64 && has_cur <= 1u64\n"
            b"    terminates by 256u64 * rem + 2u64 * top + has_cur\n"
            b"{\n"
            b"    match rem == 0u64 { true -> 0u64, false -> bad(rem - 1u64, 128u64, 1u64) }\n"
            b"}\n"
            b"machine main() -> u8 reaches none { 42u8 }",
            2,
            b"bad(rem - 1u64, 128u64, 1u64)",
        ),
        neg_case(
            "weighted-triple-unbounded-rem-refused",
            b"machine bad(rem: u64, top: u64, has_cur: u64) -> u64\n"
            b"    requires top <= 128u64 && has_cur <= 1u64\n"
            b"    terminates by 258u64 * rem + 2u64 * top + has_cur\n"
            b"{\n"
            b"    0u64\n"
            b"}\n"
            b"machine main() -> u8 reaches none { 42u8 }",
            1,
            b"machine bad",
        ),
        neg_case(
            "literal-descent-not-strict-refused",
            b"machine bad(n: u64) -> u64 terminates by n { bad(0u64) }\n"
            b"machine main() -> u8 reaches none { 42u8 }",
            2,
            b"bad(0u64)",
        ),
        neg_case(
            "literal-descent-equal-not-decreasing-refused",
            b"machine bad(n: u64) -> u64 terminates by n {\n"
            b"    match n == 1u64 { true -> bad(1u64), false -> 0u64 }\n"
            b"}\n"
            b"machine main() -> u8 reaches none { 42u8 }",
            2,
            b"bad(1u64)",
        ),
    ]

    return (
        [
            ("scalar-sentinel-ensures-and-offset-param-upper",
             encode([("app", 1)], [], [(0, pos_sentinel_and_offset)], 0, b"main", paths=["main.omg"])[0], 42),
            ("weighted-triple-rank-and-literal-descent",
             encode([("app", 1)], [], [(0, pos_weighted_triple)], 0, b"main", paths=["main.omg"])[0], 42),
        ],
        neg_cases,
    )


def field_diff_call_guarded_order_modus_tollens_and_arm_crash_cases():
    """PR #132:
    1) Callee result.<field> <=/< param - result.<other> (and slice.length)
       recorded in result_field_bounds (is_slice_len 11/12) and forwarded
       through Call return expressions in prove_result_field_param_diff.
    2) Transitive guarded unsigned order transfer (<, <=, >, >=) in
       equal_index_peer_at_length (bounded to 1 step).
    3) Positive unsigned difference discharge (a - b >= 1 / > 0) in
       active_scope_proves for modus tollens on negated conjunctions.
    4) Match-arm CrashTrap checking and Alpha trap emission with full
       crash-ceiling enforcement.
    """
    import signal

    def neg_case(name, src, status, needle):
        pkt, _, _, rows = encode([("app", 1)], [], [(0, src)], 0, b"main", paths=["main.omg"])
        return (name, pkt, (status, rows[0][1] + src.index(needle)))

    pos_field_diff_and_mt = (
        b"data Range [copy] { start: u64; count: u64; }\n"
        b"machine part(edges: @[u64], target: u64, first: u64, end: u64) -> u64\n"
        b"    requires first <= end && end <= edges.length\n"
        b"    ensures result >= first && result <= end\n"
        b"{ first }\n"
        b"machine inner_range(edges: @[u64], len: u64, target: u64) -> Range\n"
        b"    requires len <= edges.length\n"
        b"    ensures result.start <= len, result.count <= len - result.start\n"
        b"{\n"
        b"    transition {\n"
        b"        len == 0u64 || target == 0u64 -> Range { start: 0u64, count: 0u64 },\n"
        b"        _ -> {\n"
        b"            let last: u64 = len - 1u64;\n"
        b"            let start: u64 = match last == 0u64 {\n"
        b"                true -> 0u64,\n"
        b"                false -> part(edges, target, 1u64, last)\n"
        b"            };\n"
        b"            transition {\n"
        b"                edges[start] != target -> Range { start: start, count: 0u64 },\n"
        b"                edges[last] == target -> Range { start: start, count: len - start },\n"
        b"                len - start >= 1u64 && (start + 1u64 >= last || edges[start + 1u64] != target) ->\n"
        b"                    Range { start: start, count: 1u64 },\n"
        b"                _ -> {\n"
        b"                    let after_pair: u64 = start + 2u64;\n"
        b"                    let end: u64 = part(edges, target, after_pair, last);\n"
        b"                    Range { start: start, count: end - start }\n"
        b"                }\n"
        b"            }\n"
        b"        }\n"
        b"    }\n"
        b"}\n"
        b"machine wrap_range(edges: @[u64], len: u64, target: u64) -> Range\n"
        b"    requires len <= edges.length\n"
        b"    ensures result.start <= len, result.count <= len - result.start\n"
        b"{ inner_range(edges, len, target) }\n"
        b"machine slice_diff_inner(edges: @[u64]) -> Range\n"
        b"    ensures result.start <= edges.length, result.count <= edges.length - result.start\n"
        b"{ inner_range(edges, edges.length, 1u64) }\n"
        b"machine slice_diff_wrap(edges: @[u64]) -> Range\n"
        b"    ensures result.start <= edges.length, result.count <= edges.length - result.start\n"
        b"{ slice_diff_inner(edges) }\n"
        b"machine strict_inner(len: u64) -> Range\n"
        b"    requires len >= 1u64\n"
        b"    ensures result.start <= len, result.count < len - result.start\n"
        b"{ Range { start: 0u64, count: 0u64 } }\n"
        b"machine strict_wrap(len: u64) -> Range\n"
        b"    requires len >= 1u64\n"
        b"    ensures result.start <= len, result.count < len - result.start\n"
        b"{ strict_inner(len) }\n"
        b"machine main() -> u8 {\n"
        b"    let a: [u64; 5] = [1u64, 1u64, 1u64, 1u64, 2u64];\n"
        b"    let r1: Range = wrap_range(@a[..], 5u64, 1u64);\n"
        b"    let r2: Range = slice_diff_wrap(@a[..]);\n"
        b"    let r3: Range = strict_wrap(5u64);\n"
        b"    match r1.start == 1u64 && r1.count == 2u64 && r2.count == 2u64 && r3.count == 0u64 {\n"
        b"        true -> 42u8,\n"
        b"        false -> 1u8\n"
        b"    }\n"
        b"}\n"
    )

    pos_guarded_order_and_crash = (
        b"public data Trap {}\n"
        b"data Counts [copy] { written: u64; }\n"
        b"data Choice [copy] { ok: bool; idx: u64; }\n"
        b"machine assert_true(cond: bool) crashes? Trap {\n"
        b"    match cond {\n"
        b"        true -> {},\n"
        b"        false -> {\n"
        b"            crash Trap;\n"
        b"        }\n"
        b"    };\n"
        b"}\n"
        b"machine fill_a(buf: @mutable [u64], n: u64) -> Counts\n"
        b"    requires n <= buf.length\n"
        b"    ensures result.written <= buf.length\n"
        b"{ Counts { written: n } }\n"
        b"machine fill_b(buf: @mutable [u64], c: Counts) -> Counts\n"
        b"    requires c.written <= buf.length\n"
        b"    ensures result.written <= buf.length\n"
        b"{ c }\n"
        b"machine read_via_order(buf: @mutable [u64], flag: bool, c: Choice) -> u64\n"
        b"    requires buf.length >= 2u64\n"
        b"    crashes? Trap {\n"
        b"    assert_true(true);\n"
        b"    let a: Counts = fill_a(buf, 2u64);\n"
        b"    let counts: Counts = match flag { false -> a, true -> fill_b(buf, a) };\n"
        b"    let total: u64 = counts.written;\n"
        b"    let v1: u64 = match c.ok && c.idx < total { true -> buf[c.idx], false -> 0u64 };\n"
        b"    let v2: u64 = match total > c.idx { true -> buf[c.idx], false -> 0u64 };\n"
        b"    let v3: u64 = match c.idx >= total { false -> buf[c.idx], true -> 0u64 };\n"
        b"    match v1 == 42u64 && v2 == 42u64 && v3 == 42u64 { true -> 42u64, false -> 1u64 }\n"
        b"}\n"
        b"machine main() -> u8 crashes? Trap {\n"
        b"    mutable b: [u64; 3] = [10u64, 42u64, 99u64];\n"
        b"    let r: u64 = read_via_order(@mutable b[..], true, Choice { ok: true, idx: 1u64 });\n"
        b"    match r == 42u64 { true -> 42u8, false -> 1u8 }\n"
        b"}\n"
    )

    pos_arm_crash_fires = (
        b"public data Trap {}\n"
        b"machine assert_true(cond: bool) crashes? Trap {\n"
        b"    match cond {\n"
        b"        true -> {},\n"
        b"        false -> {\n"
        b"            crash Trap;\n"
        b"        }\n"
        b"    };\n"
        b"}\n"
        b"machine main() -> u8 crashes? Trap {\n"
        b"    assert_true(false);\n"
        b"    42u8\n"
        b"}\n"
    )

    neg_cases = [
        # 1. Field-diff forwarding negatives
        neg_case(
            "field-diff-call-wrong-other-field-refused",
            b"data Tri [copy] { start: u64; mid: u64; count: u64; }\n"
            b"machine inner(len: u64) -> Tri\n"
            b"    ensures result.mid <= len, result.count <= len - result.mid\n"
            b"{ Tri { start: 0u64, mid: 0u64, count: len } }\n"
            b"machine bad(len: u64) -> Tri\n"
            b"    ensures result.count <= len - result.start\n"
            b"{ inner(len) }\n"
            b"machine main() -> u8 { 42u8 }\n",
            2,
            b"ensures result.count <= len - result.start",
        ),
        neg_case(
            "field-diff-call-unbounded-arg-refused",
            b"data Range [copy] { start: u64; count: u64; }\n"
            b"machine inner(len: u64) -> Range\n"
            b"    ensures result.start <= len, result.count <= len - result.start\n"
            b"{ Range { start: 0u64, count: len } }\n"
            b"machine bad(len: u64, other: u64) -> Range\n"
            b"    ensures result.count <= len - result.start\n"
            b"{ inner(other) }\n"
            b"machine main() -> u8 { 42u8 }\n",
            2,
            b"ensures result.count <= len - result.start",
        ),
        neg_case(
            "field-diff-call-strict-escalation-refused",
            b"data Range [copy] { start: u64; count: u64; }\n"
            b"machine inner(len: u64) -> Range\n"
            b"    ensures result.start <= len, result.count <= len - result.start\n"
            b"{ Range { start: 0u64, count: len } }\n"
            b"machine bad(len: u64) -> Range\n"
            b"    ensures result.count < len - result.start\n"
            b"{ inner(len) }\n"
            b"machine main() -> u8 { 42u8 }\n",
            2,
            b"ensures result.count < len - result.start",
        ),
        # 2. Guarded order transfer negatives
        neg_case(
            "guarded-order-transfer-le-off-by-one-refused",
            b"data Counts [copy] { written: u64; }\n"
            b"machine fill(buf: @[u64]) -> Counts ensures result.written <= buf.length { Counts { written: buf.length } }\n"
            b"machine bad(buf: @[u64], i: u64) -> u64 {\n"
            b"    let c: Counts = fill(buf);\n"
            b"    let total: u64 = c.written;\n"
            b"    match i <= total { true -> buf[i], false -> 0u64 }\n"
            b"}\n"
            b"machine main() -> u8 { 42u8 }\n",
            2,
            b"buf[i]",
        ),
        neg_case(
            "guarded-order-transfer-unbounded-upper-refused",
            b"data Counts [copy] { written: u64; }\n"
            b"machine fill(n: u64) -> Counts { Counts { written: n } }\n"
            b"machine bad(buf: @[u64], n: u64, i: u64) -> u64 {\n"
            b"    let c: Counts = fill(n);\n"
            b"    let total: u64 = c.written;\n"
            b"    match i < total { true -> buf[i], false -> 0u64 }\n"
            b"}\n"
            b"machine main() -> u8 { 42u8 }\n",
            2,
            b"buf[i]",
        ),
        neg_case(
            "guarded-order-transfer-mutated-upper-refused",
            b"data Counts [copy] { written: u64; }\n"
            b"machine fill(buf: @[u64]) -> Counts ensures result.written <= buf.length { Counts { written: buf.length } }\n"
            b"machine bad(buf: @[u64], i: u64) -> u64 {\n"
            b"    let c: Counts = fill(buf);\n"
            b"    mutable total: u64 = c.written;\n"
            b"    match i < total { true -> { total = 999u64; buf[i] }, false -> 0u64 }\n"
            b"}\n"
            b"machine main() -> u8 { 42u8 }\n",
            2,
            b"buf[i]",
        ),
        # 3. Positive-difference modus tollens negatives
        neg_case(
            "modus-tollens-diff-pos-not-strictly-below-refused",
            b"machine part(first: u64, end: u64) -> u64 requires first <= end ensures result >= first && result <= end { first }\n"
            b"machine bad(len: u64) -> u64 {\n"
            b"    transition {\n"
            b"        len == 0u64 -> 0u64,\n"
            b"        _ -> {\n"
            b"            let last: u64 = len - 1u64;\n"
            b"            let start: u64 = part(0u64, len);\n"
            b"            transition {\n"
            b"                len - start >= 1u64 && start + 1u64 >= last -> 1u64,\n"
            b"                _ -> start + 2u64\n"
            b"            }\n"
            b"        }\n"
            b"    }\n"
            b"}\n"
            b"machine main() -> u8 { 42u8 }\n",
            2,
            b"+ 2u64",
        ),
        neg_case(
            "modus-tollens-diff-pos-ge2-not-entailed-refused",
            b"machine part(first: u64, end: u64) -> u64 requires first <= end ensures result >= first && result <= end { first }\n"
            b"machine bad(len: u64) -> u64 {\n"
            b"    transition {\n"
            b"        len == 0u64 -> 0u64,\n"
            b"        _ -> {\n"
            b"            let last: u64 = len - 1u64;\n"
            b"            let start: u64 = part(0u64, last);\n"
            b"            transition {\n"
            b"                len - start >= 2u64 && start + 1u64 >= last -> 1u64,\n"
            b"                _ -> start + 2u64\n"
            b"            }\n"
            b"        }\n"
            b"    }\n"
            b"}\n"
            b"machine main() -> u8 { 42u8 }\n",
            2,
            b"+ 2u64",
        ),
        # 4. Match-arm CrashTrap negatives
        neg_case(
            "match-arm-crash-missing-ceiling-refused",
            b"public data Trap {}\n"
            b"machine bad(cond: bool) {\n"
            b"    match cond { true -> {}, false -> { crash Trap; } };\n"
            b"}\n"
            b"machine main() -> u8 { 42u8 }\n",
            2,
            b"machine bad",
        ),
        neg_case(
            "match-arm-crash-caller-missing-ceiling-refused",
            b"public data Trap {}\n"
            b"machine assert_true(cond: bool) crashes? Trap {\n"
            b"    match cond { true -> {}, false -> { crash Trap; } };\n"
            b"}\n"
            b"machine caller() { assert_true(true); }\n"
            b"machine main() -> u8 { 42u8 }\n",
            2,
            b"machine caller",
        ),
        neg_case(
            "match-arm-crash-trailing-stmt-refused",
            b"public data Trap {}\n"
            b"machine bad(cond: bool) crashes? Trap {\n"
            b"    mutable x: u64 = 0u64;\n"
            b"    match cond { true -> {}, false -> { crash Trap; x = 1u64; } };\n"
            b"}\n"
            b"machine main() -> u8 { 42u8 }\n",
            2,
            b"crash Trap;",
        ),
    ]

    return (
        [
            ("field-diff-call-and-modus-tollens-pos",
             encode([("app", 1)], [], [(0, pos_field_diff_and_mt)], 0, b"main", paths=["main.omg"])[0], 42),
            ("guarded-order-transfer-and-arm-crash-ok",
             encode([("app", 1)], [], [(0, pos_guarded_order_and_crash)], 0, b"main", paths=["main.omg"])[0], 42),
            ("match-arm-crash-fires-trap",
             encode([("app", 1)], [], [(0, pos_arm_crash_fires)], 0, b"main", paths=["main.omg"])[0], -signal.SIGILL),
        ],
        neg_cases,
    )


def transitive_slice_call_multi_param_sub_monotone_and_fixed_array_len_cases():
    """Verify transitive slice-length call bounds, multi-param scalar ensures,
    unsigned subtraction monotonicity in sum ceilings, and compile-time .length
    on fixed arrays and fixed-array fields."""
    def neg_case(name, src, expected_status, needle):
        pkt, _, _, rows = encode([("app", 1)], [], [(0, src)], 0, b"main", paths=["main.omg"])
        return (name, pkt, (expected_status, rows[0][1] + src.index(needle)))

    pos_slice_and_multi = (
        b"data Bucket [copy] { ok: bool; count: u64; }\n"
        b"machine collect(buf: @[u64]) -> u64 ensures result <= buf.length { buf.length }\n"
        b"machine collect_cond(buf: @[u64]) -> Bucket\n"
        b"    ensures !result.ok || result.count <= buf.length\n"
        b"{ Bucket { ok: true, count: buf.length } }\n"
        b"machine clear(dst: @mutable [u64], count: u64)\n"
        b"    requires count <= dst.length\n"
        b"{}\n"
        b"machine use_transitive(src: @[u64], dst: @mutable [u64]) -> u64\n"
        b"    requires src.length < dst.length\n"
        b"{\n"
        b"    let n: u64 = collect(src);\n"
        b"    clear(dst, n);\n"
        b"    let v: u64 = dst[n];\n"
        b"    let b: Bucket = collect_cond(src);\n"
        b"    match b.ok {\n"
        b"        true -> {\n"
        b"            clear(dst, b.count);\n"
        b"            let v2: u64 = dst[b.count];\n"
        b"            match v == v2 { true -> v, false -> 0u64 }\n"
        b"        },\n"
        b"        false -> v\n"
        b"    }\n"
        b"}\n"
        b"machine min_u64(a: u64, b: u64) -> u64\n"
        b"    ensures result <= a\n"
        b"    ensures result <= b\n"
        b"{\n"
        b"    transition a < b { true -> a, false -> b }\n"
        b"}\n"
        b"machine takes_at_most_8(n: u64) -> u64 requires n <= 8u64 { n }\n"
        b"machine forward_second(a: u64, b: u64) -> u64 ensures result <= b { min_u64(a, b) }\n"
        b"machine index_by_second(buf: @[u64], a: u64, b: u64) -> u64\n"
        b"    requires b < buf.length\n"
        b"{\n"
        b"    let m: u64 = min_u64(a, b);\n"
        b"    buf[m]\n"
        b"}\n"
        b"machine main() -> u8 {\n"
        b"    mutable src: [u64; 2] = [10u64, 20u64];\n"
        b"    mutable dst: [u64; 4] = [1u64, 2u64, 7u64, 9u64];\n"
        b"    let r1: u64 = use_transitive(@src[..], @mutable dst[..]);\n"
        b"    let m: u64 = min_u64(100u64, 8u64);\n"
        b"    let r2: u64 = takes_at_most_8(m);\n"
        b"    let r3: u64 = forward_second(50u64, 5u64);\n"
        b"    let r4: u64 = index_by_second(@dst[..], 99u64, 3u64);\n"
        b"    let r5: u64 = min_u64(99u64, 1000000u64) + 1u64;\n"
        b"    match r1 == 7u64 && r2 == 8u64 && r3 == 5u64 && r4 == 9u64 && r5 == 100u64 {\n"
        b"        true -> 42u8,\n"
        b"        false -> 1u8\n"
        b"    }\n"
        b"}\n"
    )

    pos_sub_and_fixed_len = (
        b"public const FIXED_CONST: [u64; 3] = [4u64, 5u64, 6u64];\n"
        b"data Holder [copy] { entries: [u64; 4]; count: u64; }\n"
        b"public const CONST_HOLDER: Holder = Holder { entries: [1u64, 2u64, 3u64, 4u64], count: 2u64 };\n"
        b"machine step_sum(a: u64, b: u64) -> u64\n"
        b"    requires a + b <= 2000000u64\n"
        b"    ensures result <= 2000000u64\n"
        b"{ a + b }\n"
        b"machine shrink_sum(a: u64, b: u64) -> u64\n"
        b"    requires a + b <= 2000000u64, a > 0u64\n"
        b"    ensures result <= 2000000u64\n"
        b"{\n"
        b"    let next_a: u64 = a - 1u64;\n"
        b"    let s1: u64 = step_sum(next_a, b);\n"
        b"    let s2: u64 = next_a + b;\n"
        b"    match s1 == s2 { true -> s1, false -> 0u64 }\n"
        b"}\n"
        b"machine sum_slice(xs: @[u64]) -> u64 ensures result <= xs.length { xs.length }\n"
        b"machine inspect_holder(h: @Holder, arr: @[u64; 4], hs: @[Holder]) -> u64\n"
        b"    requires hs.length >= 1u64\n"
        b"{\n"
        b"    let c: u64 = match h.count <= h.entries.length {\n"
        b"        true -> h.count,\n"
        b"        false -> h.entries.length\n"
        b"    };\n"
        b"    let sl: u64 = sum_slice(@h.entries[..c]);\n"
        b"    let inc: u64 = c + 1u64;\n"
        b"    let elem: u64 = match c > 0u64 { true -> h.entries[c - 1u64], false -> 0u64 };\n"
        b"    let total_lens: u64 = sl + inc + arr.length + FIXED_CONST.length + CONST_HOLDER.entries.length + hs[0u64].entries.length;\n"
        b"    match elem == 20u64 { true -> total_lens, false -> 0u64 }\n"
        b"}\n"
        b"machine main() -> u8 {\n"
        b"    let s: u64 = shrink_sum(10u64, 5u64);\n"
        b"    let arr: [u64; 4] = [10u64, 20u64, 30u64, 40u64];\n"
        b"    let h: Holder = Holder { entries: [10u64, 20u64, 30u64, 40u64], count: 2u64 };\n"
        b"    let hs: [Holder; 1] = [h];\n"
        b"    let v: u64 = inspect_holder(@h, @arr, @hs[..]);\n"
        b"    let owned_len: u64 = arr.length + h.entries.length;\n"
        b"    match s == 14u64 && v == 20u64 && owned_len == 8u64 {\n"
        b"        true -> 42u8,\n"
        b"        false -> 1u8\n"
        b"    }\n"
        b"}\n"
    )

    neg_cases = [
        # 1. Transitive slice-length call negatives
        neg_case(
            "transitive-slice-call-reversed-order-refused",
            b"machine collect(buf: @[u64]) -> u64 ensures result <= buf.length { buf.length }\n"
            b"machine clear(dst: @[u64], count: u64) requires count <= dst.length {}\n"
            b"machine bad(src: @[u64], dst: @[u64]) requires dst.length <= src.length {\n"
            b"    let n: u64 = collect(src);\n"
            b"    clear(dst, n);\n"
            b"}\n"
            b"machine main() -> u8 { 42u8 }\n",
            2,
            b"clear(dst, n)",
        ),
        neg_case(
            "transitive-slice-call-strict-escalation-refused",
            b"machine collect(buf: @[u64]) -> u64 ensures result <= buf.length { buf.length }\n"
            b"machine bad(src: @[u64], dst: @[u64]) -> u64 requires src.length <= dst.length {\n"
            b"    let n: u64 = collect(src);\n"
            b"    dst[n]\n"
            b"}\n"
            b"machine main() -> u8 { 42u8 }\n",
            2,
            b"dst[n]",
        ),
        neg_case(
            "transitive-slice-call-unrelated-slice-refused",
            b"machine collect(buf: @[u64]) -> u64 ensures result <= buf.length { buf.length }\n"
            b"machine clear(dst: @[u64], count: u64) requires count <= dst.length {}\n"
            b"machine bad(src: @[u64], other: @[u64], dst: @[u64]) requires other.length <= dst.length {\n"
            b"    let n: u64 = collect(src);\n"
            b"    clear(dst, n);\n"
            b"}\n"
            b"machine main() -> u8 { 42u8 }\n",
            2,
            b"clear(dst, n)",
        ),
        # 2. Multi-param scalar ensures negatives
        neg_case(
            "multi-param-ensures-unproven-second-refused",
            b"machine bad_min(a: u64, b: u64) -> u64\n"
            b"    ensures result <= a\n"
            b"    ensures result <= b\n"
            b"{ a }\n"
            b"machine main() -> u8 { 42u8 }\n",
            2,
            b"ensures result <= b",
        ),
        neg_case(
            "multi-param-ensures-exceeds-cap-refused",
            b"machine min_u64(a: u64, b: u64) -> u64\n"
            b"    ensures result <= a\n"
            b"    ensures result <= b\n"
            b"{ transition a < b { true -> a, false -> b } }\n"
            b"machine takes8(n: u64) -> u64 requires n <= 8u64 { n }\n"
            b"machine bad(raw: u64) -> u64 {\n"
            b"    let m: u64 = min_u64(raw, 9u64);\n"
            b"    takes8(m)\n"
            b"}\n"
            b"machine main() -> u8 { 42u8 }\n",
            2,
            b"takes8(m)",
        ),
        neg_case(
            "multi-param-ensures-inclusive-slice-index-refused",
            b"machine min_u64(a: u64, b: u64) -> u64\n"
            b"    ensures result <= a\n"
            b"    ensures result <= b\n"
            b"{ transition a < b { true -> a, false -> b } }\n"
            b"machine bad(buf: @[u64], a: u64, b: u64) -> u64 requires b <= buf.length {\n"
            b"    let m: u64 = min_u64(a, b);\n"
            b"    buf[m]\n"
            b"}\n"
            b"machine main() -> u8 { 42u8 }\n",
            2,
            b"buf[m]",
        ),
        # 3. Unsigned subtraction monotonicity negatives
        neg_case(
            "sub-monotone-exceeds-cap-refused",
            b"machine step(a: u64, b: u64) -> u64 requires a + b <= 2000000u64 { a + b }\n"
            b"machine bad(a: u64, b: u64) -> u64 requires a + b <= 2000001u64, a > 0u64 {\n"
            b"    let next_a: u64 = a - 1u64;\n"
            b"    step(next_a, b)\n"
            b"}\n"
            b"machine main() -> u8 { 42u8 }\n",
            2,
            b"step(next_a, b)",
        ),
        neg_case(
            "sub-monotone-add-instead-of-sub-refused",
            b"machine step(a: u64, b: u64) -> u64 requires a + b <= 2000000u64 { a + b }\n"
            b"machine bad(a: u64, b: u64) -> u64 requires a + b <= 2000000u64 {\n"
            b"    let next_a: u64 = a + 1u64;\n"
            b"    step(next_a, b)\n"
            b"}\n"
            b"machine main() -> u8 { 42u8 }\n",
            2,
            b"step(next_a, b)",
        ),
        neg_case(
            "sub-monotone-zero-delta-tightened-cap-refused",
            b"machine step(a: u64, b: u64) -> u64 requires a + b <= 1999999u64 { a + b }\n"
            b"machine bad(a: u64, b: u64, k: u64) -> u64 requires a + b <= 2000000u64, k <= a {\n"
            b"    let next_a: u64 = a - k;\n"
            b"    step(next_a, b)\n"
            b"}\n"
            b"machine main() -> u8 { 42u8 }\n",
            2,
            b"step(next_a, b)",
        ),
        # 4. Fixed-array .length negatives
        neg_case(
            "fixed-array-len-wrong-type-refused",
            b"data Holder [copy] { entries: [u64; 4]; }\n"
            b"machine bad(h: @Holder) -> u32 {\n"
            b"    h.entries.length\n"
            b"}\n"
            b"machine main() -> u8 { 42u8 }\n",
            1,
            b"length",
        ),
        neg_case(
            "fixed-array-len-oob-index-refused",
            b"data Holder [copy] { entries: [u64; 4]; }\n"
            b"machine bad(h: @Holder) -> u64 {\n"
            b"    h.entries[h.entries.length]\n"
            b"}\n"
            b"machine main() -> u8 { 42u8 }\n",
            1,
            b"machine bad",
        ),
        neg_case(
            "fixed-array-len-non-array-field-refused",
            b"data Holder [copy] { count: u64; }\n"
            b"machine bad(h: @Holder) -> u64 {\n"
            b"    h.count.length\n"
            b"}\n"
            b"machine main() -> u8 { 42u8 }\n",
            2,
            b"machine bad",
        ),
        neg_case(
            "fixed-array-len-assign-refused",
            b"data Holder [copy] { entries: [u64; 4]; }\n"
            b"machine bad(h: @mutable Holder) {\n"
            b"    h.entries.length = 2u64;\n"
            b"}\n"
            b"machine main() -> u8 { 42u8 }\n",
            2,
            b"machine bad",
        ),
    ]

    return (
        [
            ("transitive-slice-call-and-multi-param-ensures-pos",
             encode([("app", 1)], [], [(0, pos_slice_and_multi)], 0, b"main", paths=["main.omg"])[0], 42),
            ("sub-monotone-sum-and-fixed-array-len-pos",
             encode([("app", 1)], [], [(0, pos_sub_and_fixed_len)], 0, b"main", paths=["main.omg"])[0], 42),
        ],
        neg_cases,
    )


def disj_syllogism_order_strict_ceiling_mul_floor_and_readonly_call_cases():
    """Verify scalar-order disjunctive syllogism, strict entry-order ceiling
    tightening, unsigned multiply/add floors, and read-only call guard/argument
    preservation."""
    def neg_case(name, src, expected_status, needle):
        pkt, _, _, rows = encode([("app", 1)], [], [(0, src)], 0, b"main", paths=["main.omg"])
        return (name, pkt, (expected_status, rows[0][1] + src.index(needle)))

    pos_disj_and_strict = (
        b"machine pick_disj(a: u64, b: u64, c: u64, d: u64, right: @[u64]) -> u64\n"
        b"    requires d <= right.length\n"
        b"{\n"
        b"    match a < b || c < d {\n"
        b"        false -> 0u64,\n"
        b"        true -> match {\n"
        b"            a < b -> 1u64,\n"
        b"            _ -> right[c]\n"
        b"        }\n"
        b"    }\n"
        b"}\n"
        b"machine pick_lit_disj(a: u64, c: u64, d: u64, right: @[u64]) -> u64\n"
        b"    requires d <= right.length\n"
        b"{\n"
        b"    match a < 4u64 || c < d {\n"
        b"        false -> 0u64,\n"
        b"        true -> match {\n"
        b"            a < 4u64 -> 1u64,\n"
        b"            _ -> right[c]\n"
        b"        }\n"
        b"    }\n"
        b"}\n"
        b"machine sink_u32_limit(i: u64) -> u64 requires i < 4294967295u64 { i + 1u64 }\n"
        b"machine strict_via_ne(entries: @[u64], i: u64) -> u64\n"
        b"    requires i <= entries.length\n"
        b"    requires entries.length <= 4294967295u64\n"
        b"{\n"
        b"    match i == entries.length { true -> 0u64, false -> sink_u32_limit(i) }\n"
        b"}\n"
        b"machine strict_direct(entries: @[u64], i: u64) -> u64\n"
        b"    requires i < entries.length\n"
        b"    requires entries.length <= 4294967295u64\n"
        b"{\n"
        b"    sink_u32_limit(i)\n"
        b"}\n"
        b"machine main() -> u8 {\n"
        b"    let arr: [u64; 3] = [10u64, 20u64, 30u64];\n"
        b"    let r1: u64 = pick_disj(5u64, 3u64, 2u64, 3u64, @arr[..]);\n"
        b"    let r2: u64 = pick_lit_disj(9u64, 1u64, 3u64, @arr[..]);\n"
        b"    let r3: u64 = strict_via_ne(@arr[..], 2u64);\n"
        b"    let r4: u64 = strict_direct(@arr[..], 1u64);\n"
        b"    match r1 == 30u64 && r2 == 20u64 && r3 == 3u64 && r4 == 2u64 {\n"
        b"        true -> 42u8,\n"
        b"        false -> 1u8\n"
        b"    }\n"
        b"}\n"
    )

    pos_floor_and_readonly = (
        b"machine mul_and_add_floors(n: u64, r: u64, a: u64, x: u64, y: u64) -> u64\n"
        b"    requires n <= 1000000u64, r < n, a >= 2u64, a <= 100u64, x >= 1u64, x <= 100u64, y >= 1u64, y <= 100u64\n"
        b"{\n"
        b"    let u: u64 = n * 2u64 - 1u64;\n"
        b"    let v: u64 = (a * 3u64) - 6u64;\n"
        b"    let p: u64 = (x * y) - 1u64;\n"
        b"    let s: u64 = (a + 3u64) - 5u64;\n"
        b"    u + v + p + s\n"
        b"}\n"
        b"machine same_pair(a: u64, b: u64) -> bool { a == b }\n"
        b"machine find_capped(idx: u64, a: u64, b: u64) -> u64\n"
        b"    ensures result <= 64u64\n"
        b"{\n"
        b"    match idx < 64u64 && same_pair(a, b) {\n"
        b"        true -> idx,\n"
        b"        false -> 64u64\n"
        b"    }\n"
        b"}\n"
        b"machine weight(idx: u32) -> u64 requires idx < 60u32 { (idx as u64) + 1u64 }\n"
        b"machine step(buf: @mutable [u32], sp: u64, w: u64) -> u64 requires sp <= buf.length { w }\n"
        b"machine call_with_readonly_arg(nodes: @[u64], root: u32) -> u64 {\n"
        b"    match root >= 60u32 || (root as u64) >= nodes.length {\n"
        b"        true -> 0u64,\n"
        b"        false -> {\n"
        b"            mutable stack: [u32; 4] = [0u32, 0u32, 0u32, 0u32];\n"
        b"            stack[0u64] = root;\n"
        b"            step(@mutable stack[..], 1u64, weight(root))\n"
        b"        }\n"
        b"    }\n"
        b"}\n"
        b"machine main() -> u8 {\n"
        b"    let f: u64 = mul_and_add_floors(5u64, 2u64, 3u64, 2u64, 4u64);\n"
        b"    let c1: u64 = find_capped(12u64, 7u64, 7u64);\n"
        b"    let c2: u64 = find_capped(12u64, 7u64, 8u64);\n"
        b"    let ns: [u64; 5] = [1u64, 2u64, 3u64, 4u64, 5u64];\n"
        b"    let w: u64 = call_with_readonly_arg(@ns[..], 3u32);\n"
        b"    match f == 20u64 && c1 == 12u64 && c2 == 64u64 && w == 4u64 {\n"
        b"        true -> 42u8,\n"
        b"        false -> 1u8\n"
        b"    }\n"
        b"}\n"
    )

    neg_cases = [
        # 1. Disjunctive syllogism order negatives
        neg_case(
            "disj-syllogism-unmatched-negation-refused",
            b"machine bad(a: u64, b: u64, c: u64, d: u64, right: @[u64]) -> u64 requires d <= right.length {\n"
            b"    match a < b || c < d {\n"
            b"        false -> 0u64,\n"
            b"        true -> match { a < 10u64 -> 1u64, _ -> right[c] }\n"
            b"    }\n"
            b"}\n"
            b"machine main() -> u8 { 42u8 }\n",
            2,
            b"right[c]",
        ),
        neg_case(
            "disj-syllogism-inclusive-order-refused",
            b"machine bad(a: u64, b: u64, c: u64, d: u64, right: @[u64]) -> u64 requires d <= right.length {\n"
            b"    match a < b || c <= d {\n"
            b"        false -> 0u64,\n"
            b"        true -> match { a < b -> 1u64, _ -> right[c] }\n"
            b"    }\n"
            b"}\n"
            b"machine main() -> u8 { 42u8 }\n",
            2,
            b"right[c]",
        ),
        neg_case(
            "disj-syllogism-reversed-order-refused",
            b"machine bad(a: u64, b: u64, c: u64, d: u64, right: @[u64]) -> u64 requires d <= right.length {\n"
            b"    match a < b || d < c {\n"
            b"        false -> 0u64,\n"
            b"        true -> match { a < b -> 1u64, _ -> right[c] }\n"
            b"    }\n"
            b"}\n"
            b"machine main() -> u8 { 42u8 }\n",
            2,
            b"right[c]",
        ),
        # 2. Strict entry-order ceiling tightening negatives
        neg_case(
            "strict-entry-order-ceiling-without-ne-refused",
            b"machine sink(i: u64) -> u64 requires i < 4294967295u64 { i }\n"
            b"machine bad(entries: @[u64], i: u64) -> u64\n"
            b"    requires i <= entries.length, entries.length <= 4294967295u64\n"
            b"{ sink(i) }\n"
            b"machine main() -> u8 { 42u8 }\n",
            2,
            b"sink(i)",
        ),
        neg_case(
            "strict-entry-order-ceiling-one-too-high-refused",
            b"machine sink(i: u64) -> u64 requires i < 4294967295u64 { i }\n"
            b"machine bad(entries: @[u64], i: u64) -> u64\n"
            b"    requires i <= entries.length, entries.length <= 4294967296u64\n"
            b"{ match i == entries.length { true -> 0u64, false -> sink(i) } }\n"
            b"machine main() -> u8 { 42u8 }\n",
            2,
            b"sink(i)",
        ),
        neg_case(
            "strict-entry-order-ceiling-one-too-tight-refused",
            b"machine sink(i: u64) -> u64 requires i < 4294967294u64 { i }\n"
            b"machine bad(entries: @[u64], i: u64) -> u64\n"
            b"    requires i < entries.length, entries.length <= 4294967295u64\n"
            b"{ sink(i) }\n"
            b"machine main() -> u8 { 42u8 }\n",
            2,
            b"sink(i)",
        ),
        # 3. Unsigned multiply/add floor negatives
        neg_case(
            "mul-floor-zero-factor-refused",
            b"machine bad(n: u64) -> u64 requires n <= 1000000u64 { n * 2u64 - 1u64 }\n"
            b"machine main() -> u8 { 42u8 }\n",
            2,
            b"- 1u64",
        ),
        neg_case(
            "mul-floor-sub-exceeds-product-refused",
            b"machine bad(a: u64) -> u64 requires a >= 2u64, a <= 100u64 { (a * 3u64) - 7u64 }\n"
            b"machine main() -> u8 { 42u8 }\n",
            2,
            b"- 7u64",
        ),
        neg_case(
            "mul-floor-one-factor-unbounded-refused",
            b"machine bad(x: u64, y: u64) -> u64 requires x >= 1u64, x <= 100u64, y <= 100u64 { (x * y) - 1u64 }\n"
            b"machine main() -> u8 { 42u8 }\n",
            2,
            b"- 1u64",
        ),
        # 4. Read-only guard and non-mutating argument negatives
        neg_case(
            "readonly-guard-missing-bound-conjunct-refused",
            b"machine same(a: u64, b: u64) -> bool { a == b }\n"
            b"machine bad(idx: u64, a: u64, b: u64) -> u64\n"
            b"    ensures result <= 64u64\n"
            b"{ match same(a, b) { true -> idx, false -> 64u64 } }\n"
            b"machine main() -> u8 { 42u8 }\n",
            2,
            b"ensures result <= 64u64",
        ),
        neg_case(
            "mutating-call-in-guard-refused",
            b"machine mut_check(x: @mutable u64) -> bool { $x = 100u64; true }\n"
            b"machine bad(x: @mutable u64) -> u64\n"
            b"    ensures result <= 64u64\n"
            b"{ match $x < 64u64 && mut_check(x) { true -> $x, false -> 64u64 } }\n"
            b"machine main() -> u8 { 42u8 }\n",
            2,
            b"ensures result <= 64u64",
        ),
        neg_case(
            "mutating-call-in-args-invalidates-bound-refused",
            b"machine bump(x: @mutable u64) -> u64 { $x = 99u64; 1u64 }\n"
            b"machine step(buf: @mutable [u32], sp: u64, w: u64) -> u64 requires sp <= buf.length { w }\n"
            b"machine bad() -> u64 {\n"
            b"    mutable stack: [u32; 4] = [0u32, 0u32, 0u32, 0u32];\n"
            b"    mutable n: u64 = 1u64;\n"
            b"    step(@mutable stack[..], n, bump(@mutable n))\n"
            b"}\n"
            b"machine main() -> u8 { 42u8 }\n",
            2,
            b"step(@mutable stack[..], n, bump(@mutable n))",
        ),
    ]

    return (
        [
            ("disj-syllogism-order-and-strict-ceiling-pos",
             encode([("app", 1)], [], [(0, pos_disj_and_strict)], 0, b"main", paths=["main.omg"])[0], 42),
            ("mul-add-floors-and-readonly-call-guards-pos",
             encode([("app", 1)], [], [(0, pos_floor_and_readonly)], 0, b"main", paths=["main.omg"])[0], 42),
        ],
        neg_cases,
    )


if __name__ == "__main__":
    programs, refusals = fixture_cases(ROOT / "tests/fixtures/bootstrap/compiler_cases/transitive_orders")
    programs.insert(0, ("kernel-frame-copy", kernel_frame_copy(), 42))
    pos_case, neg_cases = immutable_record_field_call_cases()
    programs.append(pos_case)
    refusals.extend(neg_cases)
    extra_pos, extra_neg = transitive_guard_and_nested_match_cases()
    programs.extend(extra_pos)
    refusals.extend(extra_neg)
    mixed_pos, mixed_neg = mixed_boolean_local_guard_cases()
    programs.extend(mixed_pos)
    refusals.extend(mixed_neg)
    slice_pos, slice_neg = slice_length_order_cases()
    programs.extend(slice_pos)
    refusals.extend(slice_neg)
    extent_pos, extent_neg = slice_length_extent_cases()
    programs.extend(extent_pos)
    refusals.extend(extent_neg)
    qbytes_pos, qbytes_neg = quoted_bytes_array_and_literal_eq_cases()
    programs.extend(qbytes_pos)
    refusals.extend(qbytes_neg)
    floor_pos, floor_neg = indexed_floor_and_discard_match_cases()
    programs.extend(floor_pos)
    refusals.extend(floor_neg)
    sum_scalar_pos, sum_scalar_neg = slice_sum_ceiling_and_scalar_upper_cases()
    programs.extend(sum_scalar_pos)
    refusals.extend(sum_scalar_neg)
    block_pos, block_neg = block_let_match_and_literal_slice_extent_cases()
    programs.extend(block_pos)
    refusals.extend(block_neg)
    nat_pos, nat_neg = nat_ranking_and_owned_record_cases()
    programs.extend(nat_pos)
    refusals.extend(nat_neg)
    fp_pos, fp_neg = field_postcondition_slice_extent_and_shared_ref_cases()
    programs.extend(fp_pos)
    refusals.extend(fp_neg)
    ce_pos, ce_neg = callee_exit_bounds_and_slice_length_sum_cases()
    programs.extend(ce_pos)
    refusals.extend(ce_neg)
    ws_pos, ws_neg = wide_u64_sum_and_slice_sum_successor_cases()
    programs.extend(ws_pos)
    refusals.extend(ws_neg)
    sf_pos, sf_neg = scalar_record_field_borrow_cases()
    programs.extend(sf_pos)
    refusals.extend(sf_neg)
    gs_pos, gs_neg = guarded_slice_subrange_cases()
    programs.extend(gs_pos)
    refusals.extend(gs_neg)
    se_pos, se_neg = scalar_slice_extent_and_offset_cases()
    programs.extend(se_pos)
    refusals.extend(se_neg)
    si_pos, si_neg = signed_i64_range_and_arithmetic_cases()
    programs.extend(si_pos)
    refusals.extend(si_neg)
    dw_pos, dw_neg = dynamic_indexed_field_and_wrapping_shift_cases()
    programs.extend(dw_pos)
    refusals.extend(dw_neg)
    cs_pos, cs_neg = const_quoted_bytes_and_packed_simd_cases()
    programs.extend(cs_pos)
    refusals.extend(cs_neg)
    sb_pos, sb_neg = subword_bounded_add_and_mul_cases()
    programs.extend(sb_pos)
    refusals.extend(sb_neg)
    wr_pos, wr_neg = wide_scaled_radix_accumulate_cases()
    programs.extend(wr_pos)
    refusals.extend(wr_neg)
    ad_pos, ad_neg = asm_demand_and_transitive_slice_term_cases()
    programs.extend(ad_pos)
    refusals.extend(ad_neg)
    oi_pos, oi_neg = offset_index_at_length_cases()
    programs.extend(oi_pos)
    refusals.extend(oi_neg)
    lf_pos, lf_neg = local_fixed_subrange_indexing_cases()
    programs.extend(lf_pos)
    refusals.extend(lf_neg)
    os_pos, os_neg = offset_sum_reassociation_and_order_cases()
    programs.extend(os_pos)
    refusals.extend(os_neg)
    sa_pos, sa_neg = sub_add_cancellation_and_guard_headroom_cases()
    programs.extend(sa_pos)
    refusals.extend(sa_neg)
    sc_pos, sc_neg = short_circuit_impure_left_cases()
    programs.extend(sc_pos)
    refusals.extend(sc_neg)
    ig_pos, ig_neg = impure_guard_call_bounds_cases()
    programs.extend(ig_pos)
    refusals.extend(ig_neg)
    ss_pos, ss_neg = stable_shared_slice_read_guard_cases()
    programs.extend(ss_pos)
    refusals.extend(ss_neg)
    eu_pos, eu_neg = exact_u64_upper_bound_cases()
    programs.extend(eu_pos)
    refusals.extend(eu_neg)
    ud_pos, ud_neg = unsigned_div_and_shift_interval_cases()
    programs.extend(ud_pos)
    refusals.extend(ud_neg)
    sn_pos, sn_neg = signed_negation_and_exit_contract_cases()
    programs.extend(sn_pos)
    refusals.extend(sn_neg)
    sm_pos, sm_neg = shifted_mask_and_bounds_cases()
    programs.extend(sm_pos)
    refusals.extend(sm_neg)
    sc2_pos, sc2_neg = signed_composed_shift_sub_cases()
    programs.extend(sc2_pos)
    refusals.extend(sc2_neg)
    sm2_pos, sm2_neg = signed_i64_multiply_cases()
    programs.extend(sm2_pos)
    refusals.extend(sm2_neg)
    nm_pos, nm_neg = nested_block_match_and_suffixed_pattern_cases()
    programs.extend(nm_pos)
    refusals.extend(nm_neg)
    mo_pos, mo_neg = modulo_order_and_field_bounds_cases()
    programs.extend(mo_pos)
    refusals.extend(mo_neg)
    si_pos2, si_neg2 = statement_arm_impure_conjunct_and_entry_u64_cases()
    programs.extend(si_pos2)
    refusals.extend(si_neg2)
    oc_pos, oc_neg = ordinary_call_stable_conjunct_and_mut_slice_len_cases()
    programs.extend(oc_pos)
    refusals.extend(oc_neg)
    lp_pos, lp_neg = literal_pair_wrapping_u32_and_stable_slice_term_cases()
    programs.extend(lp_pos)
    refusals.extend(lp_neg)
    bm_pos, bm_neg = block_armed_integer_match_and_mut_slice_chain_cases()
    programs.extend(bm_pos)
    refusals.extend(bm_neg)
    wf_pos, wf_neg = word_floor_and_wide_signed_i32_i64_cases()
    programs.extend(wf_pos)
    refusals.extend(wf_neg)
    ef_pos, ef_neg = effectful_stable_guard_entry_ceiling_and_field_sum_cases()
    programs.extend(ef_pos)
    refusals.extend(ef_neg)
    nm_mid_pos, nm_mid_neg = nested_match_arm_and_unsigned_midpoint_cases()
    programs.extend(nm_mid_pos)
    refusals.extend(nm_mid_neg)
    cm_pos, cm_neg = clamped_match_ceiling_flipped_entry_and_subrange_order_cases()
    programs.extend(cm_pos)
    refusals.extend(cm_neg)
    u32_pos, u32_neg = u32_field_order_soundness_and_forward_helper_cases()
    programs.extend(u32_pos)
    refusals.extend(u32_neg)
    cs_u32_pos, cs_u32_neg = cast_sub_indexed_u32_and_recursive_fwd_helper_cases()
    programs.extend(cs_u32_pos)
    refusals.extend(cs_u32_neg)
    dbl_pos, dbl_neg = double_offset_soundness_copy_let_match_and_match_lower_cases()
    programs.extend(dbl_pos)
    refusals.extend(dbl_neg)
    il_pos, il_neg = inner_let_match_indexed_arm_and_mut_index_at_length_cases()
    programs.extend(il_pos)
    refusals.extend(il_neg)
    ca_pos, ca_neg = case_arm_rewind_transition_row_stmt_places_and_param_exit_cases()
    programs.extend(ca_pos)
    refusals.extend(ca_neg)
    sr_pos, sr_neg = slice_read_bitand_midpoint_joined_match_and_transitive_length_cases()
    programs.extend(sr_pos)
    refusals.extend(sr_neg)
    wc_pos, wc_neg = word_ceiling_lit_add_ne_max_derived_lower_and_diff_order_cases()
    programs.extend(wc_pos)
    refusals.extend(wc_neg)
    tf_pos, tf_neg = transitive_floor_diff_index_lower_order_sum_diff_and_shift_snapshot_cases()
    programs.extend(tf_pos)
    refusals.extend(tf_neg)
    nv_pos, nv_neg = nested_value_match_i8_i16_and_successor_slice_cases()
    programs.extend(nv_pos)
    refusals.extend(nv_neg)
    sc_pr55_pos, sc_pr55_neg = shifted_cast_entry_match_binder_and_const_slice_cases()
    programs.extend(sc_pr55_pos)
    refusals.extend(sc_pr55_neg)
    ro_pr56_pos, ro_pr56_neg = readonly_call_match_and_guarded_multi_term_sum_cases()
    programs.extend(ro_pr56_pos)
    refusals.extend(ro_pr56_neg)
    sl_pr57_pos, sl_pr57_neg = slice_len_floor_and_endpoint_origin_cases()
    programs.extend(sl_pr57_pos)
    refusals.extend(sl_pr57_neg)
    za_pr58_pos, za_pr58_neg = mut_slice_write_after_call_and_zero_length_array_cases()
    programs.extend(za_pr58_pos)
    refusals.extend(za_pr58_neg)
    md_pr59_pos, md_pr59_neg = match_diff_upper_difference_ranking_and_arm_tail_calls_cases()
    programs.extend(md_pr59_pos)
    refusals.extend(md_pr59_neg)
    gp_pr60_pos, gp_pr60_neg = guarded_place_snapshot_joined_match_diff_order_and_literal_set_cases()
    programs.extend(gp_pr60_pos)
    refusals.extend(gp_pr60_neg)
    sn_pr61_pos, sn_pr61_neg = signed_negation_mul_quotient_guarded_litset_and_record_field_exit_cases()
    programs.extend(sn_pr61_pos)
    refusals.extend(sn_pr61_neg)
    ds_pr62_pos, ds_pr62_neg = disjunctive_sum_diff_readd_widened_litset_and_scalar_slice_exit_cases()
    programs.extend(ds_pr62_pos)
    refusals.extend(ds_pr62_neg)
    nt_pr63_pos, nt_pr63_neg = nested_transitions_linear_ranking_and_nonzero_entry_cases()
    programs.extend(nt_pr63_pos)
    refusals.extend(nt_pr63_neg)
    ws_pr64_pos, ws_pr64_neg = word_shrink_call_arm_match_and_record_slice_cases()
    programs.extend(ws_pr64_pos)
    refusals.extend(ws_pr64_neg)
    df_pr65_pos, df_pr65_neg = diff_floor_stmt_arm_upper_lower_exit_alias_and_incl_ne_cases()
    programs.extend(df_pr65_pos)
    refusals.extend(df_pr65_neg)
    sc_pr66_pos, sc_pr66_neg = signed_cast_diff_rank_composite_extent_and_sub_ceiling_cases()
    programs.extend(sc_pr66_pos)
    refusals.extend(sc_pr66_neg)
    hr_pr67_pos, hr_pr67_neg = helper_rank_inherit_match_trans_and_slice_eq_cases()
    programs.extend(hr_pr67_pos)
    refusals.extend(hr_pr67_neg)
    we_pr68_pos, we_pr68_neg = word_exit_value_order_field_sum_and_record_rank_cases()
    programs.extend(we_pr68_pos)
    refusals.extend(we_pr68_neg)
    sf_pr69_pos, sf_pr69_neg = slice_field_store_result_field_const_transfer_exit_and_scaled_order_cases()
    programs.extend(sf_pr69_pos)
    refusals.extend(sf_pr69_neg)
    wm_pr70_pos, wm_pr70_neg = wildcard_match_guarded_chain_max_sub_slice_offset_split_sum_and_monotone_extent_cases()
    programs.extend(wm_pr70_pos)
    refusals.extend(wm_pr70_neg)
    nr_pr71_pos, nr_pr71_neg = nested_readonly_match_chained_rank_ne_slice_subrange_and_split_extent_cases()
    programs.extend(nr_pr71_pos)
    refusals.extend(nr_pr71_neg)
    br_pr72_pos, br_pr72_neg = bare_result_subrange_call_param_ceiling_place_ne_u64_upper_and_signed_i64_guard_cases()
    programs.extend(br_pr72_pos)
    refusals.extend(br_pr72_neg)
    su_pr73_pos, su_pr73_neg = subword_unsigned_literal_rank_derived_lower_guarded_strict_and_subrange_index_cases()
    programs.extend(su_pr73_pos)
    refusals.extend(su_pr73_neg)
    se_pr74_pos, se_pr74_neg = subrange_extent_chained_ceiling_shifted_call_u64_eq_and_offset_rank_cases()
    programs.extend(se_pr74_pos)
    refusals.extend(se_pr74_neg)
    sd_pr75_pos, sd_pr75_neg = stable_disjunct_and_weighted_pair_rank_cases()
    programs.extend(sd_pr75_pos)
    refusals.extend(sd_pr75_neg)
    rf_pr76_pos, rf_pr76_neg = record_field_orders_sums_modulo_and_ne_floor_cases()
    programs.extend(rf_pr76_pos)
    refusals.extend(rf_pr76_neg)
    rl_pr77_pos, rl_pr77_neg = result_field_lower_pair_bool_match_and_match_step_cases()
    programs.extend(rl_pr77_pos)
    refusals.extend(rl_pr77_neg)
    wm_pr78_pos, wm_pr78_neg = wide_sum_ceiling_and_mutable_midpoint_cases()
    programs.extend(wm_pr78_pos)
    refusals.extend(wm_pr78_neg)
    sd_pr79_pos, sd_pr79_neg = saturating_ops_diff_ceiling_sub_monotone_and_field_slice_cases()
    programs.extend(sd_pr79_pos)
    refusals.extend(sd_pr79_neg)
    sc_pr80_pos, sc_pr80_neg = slice_ceiling_order_upper_nested_result_field_and_clamped_match_cases()
    programs.extend(sc_pr80_pos)
    refusals.extend(sc_pr80_neg)
    cs_pr81_pos, cs_pr81_neg = copy_sum_slices_weighted_rank_guard_aliases_and_sum_ceiling_cases()
    programs.extend(cs_pr81_pos)
    refusals.extend(cs_pr81_neg)
    fs_pr82_pos, fs_pr82_neg = full_subrange_reborrow_case_match_joined_lower_and_i64_min_cases()
    programs.extend(fs_pr82_pos)
    refusals.extend(fs_pr82_neg)
    sl_pr83_pos, sl_pr83_neg = slice_local_floor_i64_min_add_diff_pair_and_result_sum_eq_cases()
    programs.extend(sl_pr83_pos)
    refusals.extend(sl_pr83_neg)
    cd_pr84_pos, cd_pr84_neg = cross_depth_guard_call_slice_match_sum_guard_and_midpoint_exit_cases()
    programs.extend(cd_pr84_pos)
    refusals.extend(cd_pr84_neg)
    eq_pr85_pos, eq_pr85_neg = equation_difference_and_general_case_arm_body_cases()
    programs.extend(eq_pr85_pos)
    refusals.extend(eq_pr85_neg)
    wm_pr86_pos, wm_pr86_neg = wide_mul_transitive_ceilings_scaled_order_converging_rank_and_bool_exits_cases()
    programs.extend(wm_pr86_pos)
    refusals.extend(wm_pr86_neg)
    jb_pr87_pos, jb_pr87_neg = joined_bound_subrange_ceil_offset_step_weighted_diff_and_field_bounds_cases()
    programs.extend(jb_pr87_pos)
    refusals.extend(jb_pr87_neg)
    ms_pr88_pos, ms_pr88_neg = modulo_stable_zero_sum_field_eq_widened_order_and_varsum_mid_cases()
    programs.extend(ms_pr88_pos)
    refusals.extend(ms_pr88_neg)
    ve_pr89_pos, ve_pr89_neg = varsum_eq_field_sum_trans_scalar_plus_const_subrange_eq_and_slice_diff_cases()
    programs.extend(ve_pr89_pos)
    refusals.extend(ve_pr89_neg)
    gl_pr90_pos, gl_pr90_neg = guarded_local_rank_field_result_upper_trans_word_ceil_slice_len_eq_and_sub_sum_cases()
    programs.extend(gl_pr90_pos)
    refusals.extend(gl_pr90_neg)
    sm_pr91_pos, sm_pr91_neg = subject_match_mul_same_i64min_cmp_succ_neq_diff_floor_and_3hop_cases()
    programs.extend(sm_pr91_pos)
    refusals.extend(sm_pr91_neg)
    qo_pr92_pos, qo_pr92_neg = quotient_order_slice_floor_offset_extent_call_neq_and_wrap_match_cases()
    programs.extend(qo_pr92_pos)
    refusals.extend(qo_pr92_neg)
    cf_pr93_pos, cf_pr93_neg = const_field_upper_radix_ne_case_views_call_match_and_eq_index_cases()
    programs.extend(cf_pr93_pos)
    refusals.extend(cf_pr93_neg)
    df_pr94_pos, df_pr94_neg = diff_floor_carrier_ne_span_sum_slice_borrows_and_mut_slice_read_cases()
    programs.extend(df_pr94_pos)
    refusals.extend(df_pr94_neg)
    nc_pr95_pos, nc_pr95_neg = nested_case_coverage_conditional_contracts_and_match_order_cases()
    programs.extend(nc_pr95_pos)
    refusals.extend(nc_pr95_neg)
    zv_pr96_pos, zv_pr96_neg = zero_value_modus_tollens_and_bool_entry_cases()
    programs.extend(zv_pr96_pos)
    refusals.extend(zv_pr96_neg)
    se_pr97_pos, se_pr97_neg = subrange_exit_stable_call_and_affine_slice_borrow_cases()
    programs.extend(se_pr97_pos)
    refusals.extend(se_pr97_neg)
    sl_pr98_pos, sl_pr98_neg = subrange_lower_local_slice_and_monotone_extent_cases()
    programs.extend(sl_pr98_pos)
    refusals.extend(sl_pr98_neg)
    rd_pr99_pos, rd_pr99_neg = result_field_diff_and_weighted_triple_rank_cases()
    programs.extend(rd_pr99_pos)
    refusals.extend(rd_pr99_neg)
    sg_pr100_pos, sg_pr100_neg = shifted_guard_succ_slice_index_and_shared_record_extent_cases()
    programs.extend(sg_pr100_pos)
    refusals.extend(sg_pr100_neg)
    fs_pr101_pos, fs_pr101_neg = field_scalar_entry_local_subrange_index_and_result_slice_eq_cases()
    programs.extend(fs_pr101_pos)
    refusals.extend(fs_pr101_neg)
    rm_pr102_pos, rm_pr102_neg = record_match_call_slice_bounds_stmt_modus_ponens_and_slice_rank_cases()
    programs.extend(rm_pr102_pos)
    refusals.extend(rm_pr102_neg)
    ms_pr103_pos, ms_pr103_neg = mut_slice_guard_order_bsearch_diff_and_call_slice_ceiling_cases()
    programs.extend(ms_pr103_pos)
    refusals.extend(ms_pr103_neg)
    ss_pr104_pos, ss_pr104_neg = subrange_self_len_zero_field_and_guarded_weighted_rank_cases()
    programs.extend(ss_pr104_pos)
    refusals.extend(ss_pr104_neg)
    cs_pr105_pos, cs_pr105_neg = cast_sum_mut_rec_rank_and_assigned_bound_cases()
    programs.extend(cs_pr105_pos)
    refusals.extend(cs_pr105_neg)
    wp_pr106_pos, wp_pr106_neg = weighted_pair_field_and_triple_delta_cases()
    programs.extend(wp_pr106_pos)
    refusals.extend(wp_pr106_neg)
    rf_pr107_pos, rf_pr107_neg = record_field_exit_i64_half_window_and_pos_shr_cases()
    programs.extend(rf_pr107_pos)
    refusals.extend(rf_pr107_neg)
    ts_pr108_pos, ts_pr108_neg = transitive_signed_range_and_signed_div_mod_cases()
    programs.extend(ts_pr108_pos)
    refusals.extend(ts_pr108_neg)
    cf_pr109_pos, cf_pr109_neg = conditional_result_field_and_machine_shadowing_cases()
    programs.extend(cf_pr109_pos)
    refusals.extend(cf_pr109_neg)
    sa_pr110_pos, sa_pr110_neg = scalar_alias_guard_unsigned_interval_and_narrow_signed_cases()
    programs.extend(sa_pr110_pos)
    refusals.extend(sa_pr110_neg)
    ar_pr111_pos, ar_pr111_neg = alias_rank_guarded_div_mod_and_affine_discard_cases()
    programs.extend(ar_pr111_pos)
    refusals.extend(ar_pr111_neg)
    sl_pr112_pos, sl_pr112_neg = slice_len_div_and_wide_const_signed_cases()
    programs.extend(sl_pr112_pos)
    refusals.extend(sl_pr112_neg)
    ss_pr113_pos, ss_pr113_neg = signed_sub_sign_subword_sum_and_slice_guard_cases()
    programs.extend(ss_pr113_pos)
    refusals.extend(ss_pr113_neg)
    ap_pr114_pos, ap_pr114_neg = add_pair_wide_exit_lower_and_split_cancel_cases()
    programs.extend(ap_pr114_pos)
    refusals.extend(ap_pr114_neg)
    ce_pr114_pos, ce_pr114_neg = const_expr_array_lengths_and_subword_varsum_cases()
    programs.extend(ce_pr114_pos)
    refusals.extend(ce_pr114_neg)
    cl_pr115_pos, cl_pr115_neg = call_param_lower_and_const_expr_requires_cases()
    programs.extend(cl_pr115_pos)
    refusals.extend(cl_pr115_neg)
    cs_pr115_pos, cs_pr115_neg = chained_sum_containment_upper_diff_and_joined_bool_cases()
    programs.extend(cs_pr115_pos)
    refusals.extend(cs_pr115_neg)
    pf_pr116_pos, pf_pr116_neg = predicate_fallthrough_and_immutable_array_guard_cases()
    programs.extend(pf_pr116_pos)
    refusals.extend(pf_pr116_neg)
    ws_pr117_pos, ws_pr117_neg = wide_signed_requires_and_mul_cases()
    programs.extend(ws_pr117_pos)
    refusals.extend(ws_pr117_neg)
    rs_pr117_pos, rs_pr117_neg = radix_split_const_extent_transition_exit_and_indexed_add_cases()
    programs.extend(rs_pr117_pos)
    refusals.extend(rs_pr117_neg)
    sm_pr118_pos, sm_pr118_neg = saturating_mul_call_lower_extent_min_bridge_and_sub_slice_rank_cases()
    programs.extend(sm_pr118_pos)
    refusals.extend(sm_pr118_neg)
    so_pr119_pos, so_pr119_neg = subrange_oob_call_param_slice_diff_lit_eq_extent_and_sum_rank_cases()
    programs.extend(so_pr119_pos)
    refusals.extend(so_pr119_neg)
    mg_pr120_pos, mg_pr120_neg = mut_slice_guard_field_slice_upper_wcd_u64_diff_exit_cases()
    programs.extend(mg_pr120_pos)
    refusals.extend(mg_pr120_neg)
    st_pr121_pos, st_pr121_neg = slice_term_const_floor_extent_chain_and_sum_order_cases()
    programs.extend(st_pr121_pos)
    refusals.extend(st_pr121_neg)
    eo_pr122_pos, eo_pr122_neg = entry_order_slice_extent_and_strict_succ_order_cases()
    programs.extend(eo_pr122_pos)
    refusals.extend(eo_pr122_neg)
    kc_pr123_pos, kc_pr123_neg = entry_order_extent_strict_min_and_known_slice_term_ceiling_cases()
    programs.extend(kc_pr123_pos)
    refusals.extend(kc_pr123_neg)
    dl_pr124_pos, dl_pr124_neg = div_lower_cond_field_upper_and_mut_scalar_guard_cases()
    programs.extend(dl_pr124_pos)
    refusals.extend(dl_pr124_neg)
    si_pr125_pos, si_pr125_neg = sibling_arm_isolation_and_impure_short_circuit_cases()
    programs.extend(si_pr125_pos)
    refusals.extend(si_pr125_neg)
    rc_pr126_pos, rc_pr126_neg = record_consts_and_case_arm_transitions_cases()
    programs.extend(rc_pr126_pos)
    refusals.extend(rc_pr126_neg)
    cf_pr127_pos, cf_pr127_neg = const_fields_payload_sum_membership_and_case_match_result_bounds_cases()
    programs.extend(cf_pr127_pos)
    refusals.extend(cf_pr127_neg)
    sc_pr128_pos, sc_pr128_neg = scalar_cond_result_field_bounds_cases()
    programs.extend(sc_pr128_pos)
    refusals.extend(sc_pr128_neg)
    ce_pr129_pos, ce_pr129_neg = scalar_cond_entry_signed_div_sub_order_and_guarded_upper_cases()
    programs.extend(ce_pr129_pos)
    refusals.extend(ce_pr129_neg)
    pb_pr130_pos, pb_pr130_neg = policy_binary_guarded_local_return_cast_rank_and_projected_local_cases()
    programs.extend(pb_pr130_pos)
    refusals.extend(pb_pr130_neg)
    lm_pr131_pos, lm_pr131_neg = local_max_cast_slice_sum_cap_and_match_bool_cases()
    programs.extend(lm_pr131_pos)
    refusals.extend(lm_pr131_neg)
    ss_pr132_pos, ss_pr132_neg = scalar_sentinel_ensures_offset_upper_and_weighted_triple_rank_cases()
    programs.extend(ss_pr132_pos)
    refusals.extend(ss_pr132_neg)
    fd_pr133_pos, fd_pr133_neg = field_diff_call_guarded_order_modus_tollens_and_arm_crash_cases()
    programs.extend(fd_pr133_pos)
    refusals.extend(fd_pr133_neg)
    ts_pr134_pos, ts_pr134_neg = transitive_slice_call_multi_param_sub_monotone_and_fixed_array_len_cases()
    programs.extend(ts_pr134_pos)
    refusals.extend(ts_pr134_neg)
    ds_pr135_pos, ds_pr135_neg = disj_syllogism_order_strict_ceiling_mul_floor_and_readonly_call_cases()
    programs.extend(ds_pr135_pos)
    refusals.extend(ds_pr135_neg)
    run_cases(__doc__, programs, refusals)



