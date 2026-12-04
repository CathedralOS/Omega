"""Execute single-input returned slices and verify the loan follows the caller's argument."""
from compiler_cases import ROOT, encode, fixture_cases, run_cases
from directory_names import declaration


first = ("machine first(s:@[u8])->u8{transition s.length>0{true->read(s),_->0}"
         "machine read(s:@[u8])->u8 requires s.length>0{s[0]}}")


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


if __name__ == "__main__":
    programs, refusals = fixture_cases(ROOT / "tests/fixtures/bootstrap/compiler_cases/returned_views")
    programs.insert(0, ("product-byte-slice", product_byte_slice(), 42))
    run_cases(__doc__, programs, refusals)
