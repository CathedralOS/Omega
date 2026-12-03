"""Preserve floating literals through parsing and refuse unsupported floating values."""
from compiler_cases import run_cases

if __name__ == "__main__":
    run_cases(__doc__, [], [
        ("return", "machine main()->u8{16.0}", 2),
        ("constant", "const F:u8=.25;machine main()->u8{42}", 2),
        ("argument", "machine f(x:u8)->u8{x} machine main()->u8{f(1e-2f32)}", 2),
        ("empty-exponent", "machine main()->u8{1e+}", 1),
        ("integer-suffix", "machine main()->u8{1.0u32}", 1),
        ("retired-suffix", "machine main()->u8{1.0real}", 1),
    ])
