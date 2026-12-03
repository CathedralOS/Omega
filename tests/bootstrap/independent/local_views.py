"""Check the identity and lifetime of immutable local shared slice descriptors."""
from compiler_cases import ROOT, encode, run_cases
from directory_names import declaration
from returned_views import application, first, forward, take, words


def construction_views():
    directory = ROOT / "source/application/construction"
    packet_type = declaration((directory / "input.omg").read_bytes(), b"public data ConstructionInput")
    byte_slice = declaration((directory / "build_sources.omg").read_bytes(), b"machine byte_slice(")
    driver = (b"use input.omg as input_packet; machine main()->u8{"
              b"let mutable input:|input_packet|::ConstructionInput;"
              b"input.buffer_length=3;input.bytes[0]=71;input.bytes[1]=42;inspect(@input)}"
              b"machine inspect(input:@|input_packet|::ConstructionInput)->u8{"
              b"let left:@[u8]=byte_slice(input,0,1);let right:@[u8]=byte_slice(input,1,3);"
              b"let empty:@[u8]=byte_slice(input,3,4);"
              b"match left.length==1 && first(left)==71 && right.length==2 && empty.length==0"
              b"{true->first(right),_->7}}" + first.encode() + byte_slice)
    return encode([("app", 0)], [], [(0, driver), (0, packet_type)], 0, b"main",
                  paths=["build_sources.omg", "input.omg"])[0]


programs = [
    ("construction-views", construction_views(), 42),
    ("return-alias", application(words + "first(result(@words))", take + forward +
        "machine result(input:@[u8;2])->@[u8]{let a:@[u8]=take(input);let b:@[u8]=forward(a);b}"), 42),
    ("image-alias", application("first(result())", 'machine result()->@[u8]{let a:@[u8]="*";a}'), 42),
    ("terminal-alias", application(words + "entry(take(@words))", take +
        "machine entry(input:@[u8])->u8{let v:@[u8]=input;transition true{true->read(v),_->7}"
        "machine read(v:@[u8])->u8{let padding:[u8;4]=[1,2,3,4];first(v)}}"), 42),
]
refusals = [
    ("local-buffer", application(words + "let v:@[u8]=take(@words);words[0]=7;first(v)", take), 2),
    ("rebound-descriptor", application('let v:@[u8]="*";v="x";first(v)', ""), 1),
    ("mutable-descriptor", application('let mutable v:@[u8]="*";first(v)', ""), 2),
    ("uninitialized-descriptor", application('let v:@[u8];first(v)', ""), 2),
]

if __name__ == "__main__":
    run_cases(__doc__, programs, refusals)
