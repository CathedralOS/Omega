"""Execute single-input returned slices and verify the loan follows the caller's argument."""
from compiler_cases import ROOT, encode, fixture_cases, run_cases
from directory_names import PROTOTYPE


first = ("machine first(s:@[u8])->u8{transition s.length>0{true->read(s),_->0}"
         "machine read(s:@[u8])->u8 requires s.length>0{s[0]}}")


def returned_byte_slice():
    packet_type = b"public " + (PROTOTYPE / "input.omg").read_bytes()
    byte_slice = (PROTOTYPE / "byte_slice.omg").read_bytes()
    driver = (b"use input.omg as input_packet; machine main()->u8{"
              b"mutable input:|input_packet|::ConstructionInput;"
              b"input.buffer_length=3;input.bytes[1]=42;"
              b"match first(byte_slice(@input,1,3))==42 && first(byte_slice(@input,3,4))==0"
              b"{true->42,_->7}}" + first.encode() + byte_slice)
    return encode([("app", 0)], [], [(0, driver), (0, packet_type)], 0, b"main",
                  paths=["views.omg", "input.omg"])[0]


if __name__ == "__main__":
    programs, refusals = fixture_cases(ROOT / "tests/fixtures/bootstrap/compiler_cases/returned_views")
    programs.insert(0, ("returned-byte-slice", returned_byte_slice(), 42))
    run_cases(__doc__, programs, refusals)
