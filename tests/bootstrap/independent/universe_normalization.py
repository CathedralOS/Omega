"""Run the universe normalizer and check Exact arithmetic against available capacity."""
from compiler_cases import ROOT, run_cases
from independent.construct import encode


def whole_kernel_packet():
    main = b"""use {kernel}/levels.omg;
machine main()->u8 terminates? {
    let mutable arena:|levels|::LevelArena;
    let p:u16=|levels|::level_param(@mutable arena,0);
    let q:u16=|levels|::level_param(@mutable arena,1);
    let low:u16=|levels|::level_const(@mutable arena,2);
    let high:u16=|levels|::level_const(@mutable arena,5);
    let sx:|levels|::LevelRes=|levels|::level_succ(@mutable arena,p);
    let pair:u16=|levels|::level_max(@mutable arena,sx.handle,q);
    let rev:u16=|levels|::level_max(@mutable arena,q,sx.handle);
    let mutable args:[u16;2];args[0]=low;args[1]=high;
    let result:|levels|::LevelRes=|levels|::level_instantiate(@mutable arena,pair,@args[..]);
    let missing:|levels|::LevelRes=|levels|::level_instantiate(@mutable arena,pair,@args[0..1]);
    let match_max:bool=|levels|::levels_equal(@arena,pair,rev);
    let proper:bool=|levels|::level_leq(@arena,low,high);
    let inverse:bool=|levels|::level_leq(@arena,high,low);
    match result.err==|levels|::ERR_OK && result.handle==high &&
        missing.err==|levels|::ERR_UNBOUND_LEVEL_PARAM && match_max && proper && !inverse
        {true->42,_->7}
}"""
    levels = (ROOT / "source/subsystems/compiler/math-kernel/levels.omg").read_bytes()
    return encode(
        [("app", 0), ("kernel", 1)], [(0, 1, "kernel")],
        [(0, main), (1, levels)], 0, b"main", paths=["main.omg", "levels.omg"],
    )[0]


def normal_form():
    source = (ROOT / "source/subsystems/compiler/math-kernel/levels.omg").read_text()
    return source[:source.index("machine norm_find_param(")] + """
        machine main()->u8 terminates? {
            let mutable arena:LevelArena;
            let c:u16=level_const(@mutable arena,3);
            let p:u16=level_param(@mutable arena,7);
            let raised:LevelRes=level_succ(@mutable arena,p);
            let mixed:u16=level_max(@mutable arena,raised.handle,c);
            let repeat:u16=level_max(@mutable arena,p,mixed);
            let form:NormalLevel=level_normalize(@arena,repeat);
            let plain:NormalLevel=level_normalize(@arena,c);
            match form.constant==3u64 && form.param_len==1u8 && form.param_ids[0]==7u32 &&
                form.param_offs[0]==1u64 && plain.constant==3u64 && plain.param_len==0u8
                {true->42,_->7}
        }"""


def sum_source(width, guard, result):
    maximum = 2**width - 1
    return f"""machine sum(a:u{width},b:u{width},c:u{width})->u{width} {{
        match {guard} {{true->{result},_->{maximum}}}}}
        machine main()->u8 {{match sum({maximum-42},42,0)=={maximum}u{width} &&
            sum(41,1,0)==42u{width} && sum({maximum},1,0)=={maximum}u{width}
            {{true->42,_->7}}}}"""


PROGRAMS = (
    ("complete-kernel-package", whole_kernel_packet(), 42),
    ("production-normalizer", normal_form(), 42),
    ("word-limit", sum_source(32, "a<=4294967295-b", "a+b"), 42),
    ("wide-limit", sum_source(64, "a<=18446744073709551615-b", "a+b"), 42),
    ("reversed-guard-and-operands", sum_source(64, "18446744073709551615-b>=a", "b+a"), 42),
    ("fallback", """machine add(x:u64,y:u64)->u64 {
        match x>18446744073709551615-y {true->0,_->x+y}}
        machine main()->u8 {match add(18446744073709551615,1)==0u64 &&
            add(18446744073709551614,1)==18446744073709551615u64 {true->42,_->7}}""", 42),
    ("nonmaximum-limit", """machine add(a:u32,b:u32,limit:u32)->u32 requires b<=limit {
        match a<=limit-b {true->a+b,_->0}}
        machine main()->u8 {match add(40,2,42)==42u32 && add(40,2,41)==0u32 {true->42,_->7}}""", 42),
)
REFUSALS = (
    ("different-addend", sum_source(64, "a<=18446744073709551615-b", "a+c"), 2),
    ("different-subtrahend", sum_source(32, "a<=4294967295-c", "a+b"), 2),
    ("inverted-guard", sum_source(64, "a>=18446744073709551615-b", "a+b"), 2),
    ("guard-with-unrelated-alternative", sum_source(32, "a<3 || a<=4294967295-b", "a+b"), 2),
    ("unsafe-subtraction-in-guard", sum_source(64, "a<=18446744073709551614-b", "a+b"), 2),
    ("wide-subtraction-underflow", """machine sub(v:u64)->u64 {18446744073709551614-v}
        machine main()->u8 {42}""", 2),
)


if __name__ == "__main__":
    run_cases(__doc__, PROGRAMS, REFUSALS)
