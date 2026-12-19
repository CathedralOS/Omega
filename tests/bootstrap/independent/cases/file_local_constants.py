"""Evaluate cross-file constant initializers with unit-local expression rows."""
if __package__:
    from .compiler_cases import encode, run_cases
else:
    from compiler_cases import encode, run_cases


def constants(first):
    # 33 expression nodes per initializer. Each file fits the 16384-node
    # arena. Together the files exercise the normal per-file compilation path.
    expression = "+".join(["1"] * 17)
    return "".join(f"const C{i}:u32={expression};" for i in range(first, first + 250))


caller = ("use part1.omg;data Result=|part1|::Byte;"
          "const Answer:u32=|part1|::Base+Extra;const Extra:u32=20;const Seed:u32=20;"
          "machine main()->Result{match Answer==42 {true->42,_->7}}")
provider = "use main.omg;data Byte=u8;const Base:u32=|main|::Seed+2;const Extra:u32=5;"

def mixed_units():
    first = ("use part8.omg; data Result=|part8|::Byte; "
             "machine main()->Result { |part8|::answer() } public const Seed:u32=41;")
    last = ("use main.omg; public data Byte=u8; "
            "data Status [copy]{case Ready;case Done;} "
            "const Status::SEED:u32=|main|::Seed; "
            "public machine answer()->Byte {match Status::SEED==41 {true->42,_->1}}")
    middle = tuple(f"machine helper{i}()->u8{{{i}}}" for i in range(1, 8))
    return (first + constants(0), *middle, last + constants(250))


def payload_units():
    # The second file's record, case, payload field and parameter all follow
    # different declarations in the same tables in the first file.
    first = ("use part1.omg; data First [copy]{prefix:u8;} "
             "data Earlier [copy]{case Empty;case Value(byte:u8);} "
             "machine earlier(dummy:u8)->u8{dummy} machine main()->u8{|part1|::score(42)}")
    second = ("data Packet [copy]{answer:u8;} data Choice [copy]{case Miss;case One(packet:Packet);} "
              "public machine score(raw:u8)->u8{let p:Packet=Packet{answer:raw}; "
              "let hit:Choice=Choice::One{packet:p}; "
              "transition hit{Choice::One{packet as found}->found.answer,_->0}}")
    return (first + constants(0), second + constants(250))


def service_later_data_units(target_decl, stale_decl):
    # Staged mode resets parser counts after indexing each file, so the last
    # indexed file's local data_items[0] remains in parser.data_items[0] while
    # check_service_declarations checks an earlier file's boundary trait
    # against a later file's data declaration (global index 0). Keeping the
    # unused lifetime-parameterized helper in a dependency package leaves it
    # out of subject demand while still exercising staged indexing.
    main = ("use {dep}/service.omg; use {dep}/stale.omg; machine main()->u8{42}" +
            constants(0) + " " * 262144).encode("utf-8")
    service = ("use types.omg; public boundary trait LaterSvc {"
               " machine act(x:i32)->|types|::Target reaches LaterSvc; }").encode("utf-8")
    later = (target_decl + constants(250)).encode("utf-8")
    stale = stale_decl.encode("utf-8")
    return encode(
        [("app", 0), ("dep", 0)],
        [(0, 1, "dep")],
        [(0, main), (1, service), (1, later), (1, stale)],
        0, b"main",
        paths=["main.omg", "service.omg", "types.omg", "stale.omg"],
    )[0]


sum_bound_ok = (
    "const LIMIT:u32=64;"
    "machine add(a:u32,b:u32)->u32 requires a<LIMIT,b<LIMIT,a+b<LIMIT{a+b}"
    "machine main()->u8{let x:u32=20;let y:u32=22;"
    "transition x<LIMIT && y<LIMIT && x+y<LIMIT {true->match add(x,y)==42 {true->42,_->1},_->0}}"
)

bitmask_bound_ok = (
    "const CAP:u32=1024;"
    "machine slot(idx:u32)->u8 requires idx<CAP{42}"
    "machine main()->u8{let v:u32=9999;let idx:u32=v & 1023;slot(idx)}"
)

nested_match_sum_ok = (
    "machine take(v:u32)->u8 requires v<65535{match v==42 {true->42,_->1}}"
    "machine step(kind:u8,sc:u32,b:u32)->u8{"
    "let csc:u32=match kind==2 || kind==3 {true->0,_->match b<=1 && sc<=65533 {true->sc+b,_->65534}};"
    "take(csc)}"
    "machine main()->u8{step(0,41,1)}"
)

def deferred_dependency_units(const_body, nested_requires):
    # Closures >= 32 KiB index dependency units in deferred mode (mode 2).
    # `consts.omg` has no demanded machines and stays Deferred, so its const
    # initializer must remain intact. `nested.omg` is expanded on demand and
    # must populate nested_parameter_len for prepare_nested_parameters.
    main = (
        "use {dep}/consts.omg as consts;\n"
        "use {dep}/nested.omg as nested;\n"
        "public machine main() -> u8 {\n"
        "    let sub: u8 = |nested|::add_nested(10u8, 12u8);\n"
        "    transition sub <= 200u8 {\n"
        "        true -> match |consts|::BASE + sub == 42u8 { true -> 42u8, _ -> 1u8 },\n"
        "        _ -> 1u8\n"
        "    }\n"
        "}\n" + " " * 33000
    ).encode("utf-8")
    consts = (
        f"public const BASE: u8 = {const_body};\n"
        "public machine unused_helper(v: u8) -> u8 { v }\n"
    ).encode("utf-8")
    nested = (
        f"public machine add_nested(a: u8, b: u8) -> u8 {nested_requires} {{\n"
        "    transition true { true -> combine(a, b) }\n"
        f"    machine combine(x: u8, y: u8) -> u8 {nested_requires.replace('a', 'x').replace('b', 'y')} {{ x + y }}\n"
        "}\n"
    ).encode("utf-8")
    return encode(
        [("app", 0), ("dep", 0)],
        [(0, 1, "dep")],
        [(0, main), (1, consts), (1, nested)],
        0, b"main",
        paths=["main.omg", "consts.omg", "nested.omg"],
    )[0]


def preflight_utf8_units(dep_bytes):
    main = (
        b"use {dep}/dep.omg as dep;\n"
        b"public machine main() -> u8 { |dep|::f() }\n" + b" " * 33000
    )
    return encode(
        [("app", 0), ("dep", 0)],
        [(0, 1, "dep")],
        [(0, main), (1, dep_bytes)],
        0, b"main",
        paths=["main.omg", "dep.omg"],
    )[0]


if __name__ == "__main__":
    run_cases(__doc__, [("cross-file", (caller + constants(0), provider + constants(250)), 42),
                        ("linked-payload", payload_units(), 42),
                        ("later-file", mixed_units(), 42),
                        ("named-const-sum-bound", sum_bound_ok, 42),
                        ("bitmask-bound", bitmask_bound_ok, 42),
                        ("nested-match-bounded-sum", nested_match_sum_ok, 42),
                        ("staged-service-later-data-lifetimes",
                         service_later_data_units(
                             "public data Target requires false {}",
                             "data Stale<'a> { bytes: @'a [u8]; }",
                         ), 42),
                        ("deferred-dep-const-and-nested-params",
                         deferred_dependency_units(
                             "20u8",
                             "requires a <= 100u8, b <= 100u8",
                         ), 42),
                        ("preflight-valid-utf8-comment",
                         preflight_utf8_units(
                             b"// em-dash \xe2\x80\x94 and emoji \xf0\x9f\x9a\x80\n"
                             b"public machine f() -> u8 { let used: u8 = 42u8; used }\n"
                         ), 42)],
              [("cross-file-cycle", (caller, provider.replace("|main|::Seed", "|main|::Answer")), 1),
               ("named-const-sum-bound-unguarded",
                sum_bound_ok.replace("x<LIMIT && y<LIMIT && x+y<LIMIT", "x<LIMIT && y<LIMIT"), 2),
               ("named-const-sum-bound-wrong-type",
                sum_bound_ok.replace("const LIMIT:u32=64;", "const LIMIT:u64=64;"), 2),
               ("bitmask-bound-too-wide",
                bitmask_bound_ok.replace("v & 1023", "v & 1024"), 2),
               ("nested-match-bounded-sum-overflow",
                nested_match_sum_ok.replace("sc<=65533", "sc<=65534"), 2),
               ("nested-match-bounded-sum-addend-too-wide",
                nested_match_sum_ok.replace("b<=1", "b<=2"), 2),
               ("staged-service-later-data-missing-lifetime",
                service_later_data_units(
                    "public data Target<'a> { bytes: @'a [u8]; }",
                    "data Plain { x: u8; }",
                ), 1),
               ("deferred-dep-const-bad-initializer",
                deferred_dependency_units(
                    "true",
                    "requires a <= 100u8, b <= 100u8",
                ), 1),
               ("deferred-dep-nested-param-overflow",
                deferred_dependency_units(
                    "20u8",
                    "",
                ), 2),
               ("preflight-invalid-utf8-line-comment",
                preflight_utf8_units(
                    b"// bad utf8 \xff here\npublic machine f() -> u8 { 42u8 }\n"
                ), 1),
               ("preflight-invalid-utf8-block-comment",
                preflight_utf8_units(
                    b"/* bad utf8 \xfe here */\npublic machine f() -> u8 { 42u8 }\n"
                ), 1),
               ("preflight-invalid-utf8-in-string",
                preflight_utf8_units(
                    b'public machine f() -> u8 { let s = "hi\xff"; 42u8 }\n'
                ), 1),
               ("preflight-invalid-utf8-after-lex-error",
                preflight_utf8_units(
                    b'public machine f() -> u8 { let s = "unterminated\n// trailing \xff\n42u8 }\n'
                ), 1),
               ("preflight-invalid-utf8-outside",
                preflight_utf8_units(
                    b"public machine f() -> u8 { \x80 42u8 }\n"
                ), 1)])
