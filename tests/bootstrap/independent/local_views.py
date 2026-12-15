"""Check the identity and lifetime of immutable local shared slice descriptors."""
from compiler_cases import ROOT, encode, fixture_cases, run_cases
from directory_names import PROTOTYPE
from returned_views import first


def local_views():
    packet_type = b"public " + (PROTOTYPE / "input.omg").read_bytes()
    byte_slice = (PROTOTYPE / "byte_slice.omg").read_bytes()
    driver = (b"use input.omg as input_packet; machine main()->u8{"
              b"mutable input:|input_packet|::ConstructionInput;"
              b"input.buffer_length=3;input.bytes[0]=71;input.bytes[1]=42;inspect(@input)}"
              b"machine inspect(input:@|input_packet|::ConstructionInput)->u8{"
              b"let left:@[u8]=byte_slice(input,0,1);let right:@[u8]=byte_slice(input,1,3);"
              b"let empty:@[u8]=byte_slice(input,3,4);"
              b"match left.length==1 && first(left)==71 && right.length==2 && empty.length==0"
              b"{true->first(right),_->7}}" + first.encode() + byte_slice)
    return encode([("app", 0)], [], [(0, driver), (0, packet_type)], 0, b"main",
                  paths=["views.omg", "input.omg"])[0]


if __name__ == "__main__":
    programs, refusals = fixture_cases(ROOT / "tests/fixtures/bootstrap/compiler_cases/local_views")
    programs.insert(0, ("local-views", local_views(), 42))
    run_cases(__doc__, programs, refusals)
