"""Check residual-capacity contracts, guarded calls and array subscripts on Alpha."""
from compiler_cases import run_cases


def index_program(contract="i < 43 - start", actual="30,12", width="u32"):
    return f"""data Table {{items:[u8;43];}}
        machine read(table:@Table,start:{width},i:{width})->u8 requires {contract} {{
            table.items[start+i]
        }}
        machine main()->u8 {{
            let mutable table:Table;
            table.items[42]=42;
            read(@table,{actual})
        }}"""


def guarded(guard, actual="start,i", contract="i < 43 - start", call="30,12"):
    return f"""const LIMIT:u32=43;
        machine sum(start:u32,i:u32)->u32 requires {contract} {{start+i}}
        machine guarded(start:u32,i:u32)->u32 {{
            transition {guard} {{true->sum({actual}),_->0}}
        }}
        machine main()->u8 {{match guarded({call})==42u32 {{true->42,_->7}}}}"""


PROGRAMS = (
    ("last-slot", index_program(), 42),
    ("inclusive-endpoint", index_program("i <= 42 - start"), 42),
    ("wide-index", index_program(width="u64"), 42),
    ("guarded-difference", guarded("start < LIMIT && i < LIMIT - start"), 42),
    ("sum-to-difference", guarded("start <= 100 && i <= 100 && i+start<=42"), 42),
    ("permuted-operands", guarded("start < LIMIT && i < LIMIT-start", actual="i,start"), 42),
    ("zero-capacity", """machine f(a:u32,b:u32)->u32 requires a<=0-b {a+b}
        machine main()->u8 {match f(0,0)==0u32 {true->42,_->7}}""", 42),
)
REFUSALS = (
    ("one-past-last-slot", index_program(actual="42,1"), 2),
    ("underflow-before-subscript", index_program(actual="44,0"), 2),
    ("weaker-difference", guarded("start<=LIMIT && i<=LIMIT-start"), 2),
    ("unguarded-subtraction", guarded("i<LIMIT-start"), 2),
    ("wrong-operand", guarded("start<LIMIT && i<LIMIT-start", actual="start,start"), 2),
    ("wrong-minuend", index_program("i<start-43"), 2),
    ("larger-array-index", index_program("i<=43-start"), 2),
    ("strict-zero", index_program("i<0-start",actual="0,0"), 2),
)


if __name__ == "__main__":
    run_cases(__doc__, PROGRAMS, REFUSALS)
