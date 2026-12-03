"""Prove unsigned arithmetic along the selected comparison path."""
from compiler_cases import run_cases


def scan(condition, *, arguments="3,4,39", contract="n<=4,pos<64",
         parameters="m:u32,n:u32,pos:u32", before=""):
    return f"""
        machine scan({parameters})->u8 requires {contract} {{
            {before}
            transition {condition} {{true->42,_->7}}
        }}
        machine main()->u8 {{scan({arguments})}}
    """


def call_under_comparison(comparison):
    return f"""
        machine checked(m:u32)->u8 requires m<=3 {{42}}
        machine scan(m:u32,n:u32)->u8 requires n<=4 {{
            transition {comparison} {{true->checked(m),_->7}}
        }}
        machine main()->u8 {{scan(3,4)}}
    """


PROGRAMS = (
    ("guarded-add", scan("m<n && (pos+m)==42"), 42),
    ("guarded-inclusive", scan("m<=n && (pos+m)==42"), 42),
    ("reverse-spelling", scan("n>m && (pos+m)==42"), 42),
    ("disjunction", scan("m>=n || (pos+m)==42"), 42),
    ("guarded-product", scan("m<n && (pos*m)==117"), 42),
    ("short-circuit", scan("m<n && (pos+m)==42", arguments="4294967295,4,39"), 7),
    ("strict-call-bound", call_under_comparison("m<n"), 42),
)
REFUSALS = (
    ("reversed-order", scan("n<m && (pos+m)==42"), 2),
    ("opposite-path", scan("m<n || (pos+m)==42"), 2),
    ("missing-upper-bound", scan("m<n && (pos+m)==42", contract="pos<64"), 2),
    ("different-operand", scan("pos<n && (pos+m)==42"), 2),
    ("written-upper-bound", scan("m<n && (pos+m)==42", parameters="m:u32,mutable n:u32,pos:u32",
                                 before="n=4294967295;"), 2),
    ("inclusive-call-bound", call_under_comparison("m<=n"), 2),
)


if __name__ == "__main__":
    run_cases(__doc__, PROGRAMS, REFUSALS)
