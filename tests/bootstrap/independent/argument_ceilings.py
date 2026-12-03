"""Prove exact unsigned argument ceilings from the same checked operands."""
from compiler_cases import run_cases


def bounded(term="a+b", limit="<=12", bounds="a<=4,b<=8", args="4,8",
            word="u32", formals=None, before=""):
    formals = formals or f"a:{word},b:{word}"
    return f"""
    machine pick(n:{word})->u8 requires n{limit} {{42}}
    machine route({formals})->u8 requires {bounds} {{
        {before} let n:{word}={term}; pick(n)
    }}
    machine main()->u8 {{route({args})}}
    """


SUM_GUARD = bounded("a+b+c", "<64", "a<64,b<5,c<9,a+b+c<64", "4,1,2",
                    formals="a:u32,b:u32,c:u32")
INDEX = ('machine read(cells:@[u8;64],a:u32,b:u32,c:u32)->u8 '
         'requires a<64,b<5,c<9,a+b+c<64 {cells[a+b+c]} '
         'machine main()->u8 {let mutable cells:[u8;64];cells[7]=42;read(@cells,4,1,2)}')
PRODUCTS = (
    ("fixed-array-offset", INDEX, 42),
    ("sum-maximum", bounded(), 42),
    ("sum-strict", bounded("b+a", "<13"), 42),
    ("sum-looser", bounded(limit="<=16"), 42),
    ("sum-zero", bounded(limit="<=8", bounds="a<=0,b<=8", args="0,8"), 42),
    ("product-maximum", bounded("a*b", "<=32"), 42),
    ("nested", bounded("a*b+c", "<=41", "a<=4,b<=8,c<=9", "4,8,9",
                       formals="a:u32,b:u32,c:u32"), 42),
    ("word", bounded(word="u64"), 42),
    ("term-as-scalar", SUM_GUARD, 42),
)
REFUSALS = (
    ("wrong-index", INDEX.replace("cells[a+b+c]", "cells[a+a+c]"), 2),
    ("sum-understated", bounded(limit="<=11"), 2),
    ("product-understated", bounded("a*b", "<32"), 2),
    ("different-scalar", SUM_GUARD.replace("let n:u32=a+b+c", "let n:u32=a+a+c"), 2),
    ("stale-operand", bounded(formals="mutable a:u32,b:u32", before="a=50;"), 2),
    ("upper-high-limb", bounded(word="u64", bounds="a<=4294967300u64,b<=8"), 2),
    ("wide-product", bounded("a*b", "<=100", "a<=60000,b<=60000"), 2),
    ("wrapping", bounded("a +% b"), 2),
)


if __name__ == "__main__":
    run_cases(__doc__, PRODUCTS, REFUSALS)
