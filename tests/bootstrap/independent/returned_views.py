"""Execute single-input returned slices and verify the loan follows the caller's argument."""
from compiler_cases import ROOT, encode, run_cases
from directory_names import declaration


first = ("machine first(s:@[u8])->u8{transition s.length>0{true->read(s),_->0}"
         "machine read(s:@[u8])->u8 requires s.length>0{s[0]}}")
take = "machine take(words:@[u8;2])->@[u8]{@words[..]}"
forward = "machine forward(view:@[u8])->@[u8]{view}"
words = "let mutable words:[u8;2]=[42,43];"
write = "machine change(view:@[u8],dst:@mutable [u8;2])->u8{dst[0]=7;first(view)}"


def application(body, helpers):
    return "machine main()->u8{" + body + "}" + first + helpers


def product_byte_slice():
    directory = ROOT / "source/application/construction"
    packet_type = declaration((directory / "input.omg").read_bytes(), b"public data ConstructionInput")
    byte_slice = declaration((directory / "build_sources.omg").read_bytes(), b"machine byte_slice(")
    # The driver uses the production declaration in its own file so its private
    # byte_slice entry keeps the same visibility as in the complete module.
    driver = (b"use input.omg as input_packet; machine main()->u8{"
              b"let mutable input:|input_packet|::ConstructionInput;"
              b"input.buffer_length=3;input.bytes[1]=42;"
              b"match first(byte_slice(@input,1,3))==42 && first(byte_slice(@input,3,4))==0"
              b"{true->42,_->7}}" + first.encode() + byte_slice)
    return encode([("app", 0)], [], [(0, driver), (0, packet_type)], 0, b"main",
                  paths=["build_sources.omg", "input.omg"])[0]


programs = [
    ("product-byte-slice", product_byte_slice(), 42),
    ("two-live-results", application(words + "let other:[u8;2]=[71,72];both(take(@words),take(@other))",
        take + "machine both(a:@[u8],b:@[u8])->u8{match first(a)==42 && first(b)==71{true->42,_->7}}"), 42),
    ("transitive-return", application(words + "first(forward(take(@words)))", forward + take), 42),
    ("subrange", application(words + "first(rest(take(@words)))", take +
        'machine rest(v:@[u8])->@[u8]{transition v.length>0{true->tail(v),_->""}'
        'machine tail(v:@[u8])->@[u8] requires v.length>0{@v[1..]}}'), 43),
    ("loan-ends-after-consumer", application(words + "let answer:u8=first(take(@words));words[0]=7;answer", take), 42),
    ("unrelated-mutation", application(words + "let mutable other:[u8;2]=[0,0];change(take(@words),@mutable other)",
                                       take + write), 42),
    ("retained-caller-frame", application(words +
        "transition true{true->consume(forward(take(@words))),_->7}"
        "machine consume(v:@[u8])->u8{let padding:[u8;8]=[1,2,3,4,5,6,7,8];first(v)}", take + forward), 42),
]
refusals = [
    ("overlapping-mutation", application(words + "change(forward(take(@words)),@mutable words)", take + forward + write), 1),
    ("local-result", application("first(bad())", take + "machine bad()->@[u8]{" + words + "take(@words)}"), 1),
    ("unrelated-result", application(words + "first(bad(@words))",
        take + "machine bad(p:@[u8;2])->@[u8]{let local:[u8;2]=[7,8];take(@local)}"), 1),
    ("terminal-escape", application("first(bad())", "machine bad()->@[u8]{" + words +
        'transition true{true->jump(@words),_->""}machine jump(s:@[u8;2])->@[u8]{@s[..]}}'), 1),
    ("ambiguous-source", application('first(bad("*","*"))', "machine bad(a:@[u8],b:@[u8])->@[u8]{a}"), 2),
]

if __name__ == "__main__":
    run_cases(__doc__, programs, refusals)
