"""Exercise checked shared fixed-array recasts through the independent constructor."""
from compiler_cases import run_cases
from returned_views import application, words, write


array_view = "machine as_view(buf:@[u8;2])->@[u8]{buf as @[u8]}"
programs = [
    ("shared-parameter", application(words + "first(as_view(@words))", array_view), 42),
    ("shared-local", application(words + "first((@words) as @[u8])", ""), 42),
    ("local-full-range", application(words + "local(@words)",
        "machine local(a:@[u8;2])->u8{let s:@[u8]=a as @[u8];match s.length==2{true->first(s),_->0}}"), 42),
    ("projected-field", "data Record { padding:u64; bytes:[u8;2]; }"
        "machine main()->u8{let mutable r:Record;r.bytes[1]=42;second((@r.bytes) as @[u8])}"
        "machine second(s:@[u8])->u8 requires s.length>=2{s[1]}", 42),
    ("u16-stride", "machine tail(view:@[u16])->u16 requires view.length>=2{view[1]}"
        "machine widen(a:@[u16;3])->u16{tail(a as @[u16])}"
        "machine main()->u8{let mutable a:[u16;3];a[0]=512;a[1]=513;"
        "match widen(@a)==513u16{true->42,_->7}}", 42),
    ("following-write", application(words + "let x:u8=first(as_view(@words));words[0]=1;x", array_view), 42),
]
refusals = [
    ("owned-array", application(words + "first(words as @[u8])", ""), 1),
    ("bare-array-reference", application(words + "first(@words)", ""), 1),
    ("overlapping-borrow", application(words + "change((@words) as @[u8],@mutable words)", write), 2),
    ("held-local-array", application(words + "let s:@[u8]=(@words) as @[u8];words[0]=7;first(s)", ""), 2),
    ("through-return-conflict", application(words + "change(as_view(@words),@mutable words)", array_view + write), 1),
    ("escaping-local", application("first(bad())", "machine bad()->@[u8]{" + words + "(@words) as @[u8]}"), 1),
    ("incompatible-element", application(words + "let bad:@[u16]=(@words) as @[u16];42", ""), 2),
    ("destination-access", application(words + "let bad:@mutable [u8]=(@words) as @mutable [u8];42", ""), 2),
    ("unsupported-bit-pattern", "machine bitcast(value:i64)->u64{let bits:@u64=@value as @u64;$bits}"
        "machine main()->u8{42}", 2),
]

if __name__ == "__main__":
    run_cases(__doc__, programs, refusals)
