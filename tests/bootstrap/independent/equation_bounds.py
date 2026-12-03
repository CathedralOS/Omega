"""Compare caller equations using the substituted operands, including across units."""
from compiler_cases import run_cases


ACCEPT = """public machine accept(size:u32,count:u32,extra:u32)->u8
requires size==(2*count)+extra {42}"""
COMPUTE = """machine compute(count:u32,extra:u32)->u8 requires count<=4,extra<=8 {
    let size:u32=(2*count)+extra;
    accept(size,count,extra)
}"""
RELAY = """machine relay(size:u32,count:u32,extra:u32)->u8
requires size==(2*count)+extra {accept(size,count,extra)}"""


def call(expression):
    return "machine main()->u8 {" + expression + "}"


# The math kernel uses the same size to select a slice and enter its checker.
BLOCK = """
public data Entry [copy] { value:u8; }
machine read(view:@[Entry], pos:u32, count:u32, extra:u32)->u8
requires pos<64, count>0, count<=4, extra<=8 {
    let size:u32=(2*count)+extra;
    transition ((pos+size) as u64) <= view.length && (pos as u64) < view.length {
        true -> inside(view,pos,count,extra,size),
        _ -> 7
    }
    machine inside(view:@[Entry],pos:u32,count:u32,extra:u32,size:u32)->u8
    requires pos<64, (pos as u64)<view.length, ((pos+size) as u64)<=view.length, size==(2*count)+extra {
        view[pos as u64].value
    }
}
machine main()->u8 {
    let entries:[Entry;4]=[Entry {value:42}, Entry {value:1}, Entry {value:2}, Entry {value:3}];
    read(@entries[..],0,1,2)
}
"""

PROGRAMS = (
    ("exact-initializer", ACCEPT + COMPUTE + call("compute(1,2)"), 42),
    ("constant-arithmetic", ACCEPT + call("accept(4,1,2)"), 42),
    ("zero-product", ACCEPT + call("accept(2,0,2)"), 42),
    ("constant-equality", "machine f(x:u32)->u8 requires x==4 {42}" + call("f(4)"), 42),
    ("parameter-equality", "machine f(n:u32,m:u32)->u8 requires n==m {42}" + call("f(7,7)"), 42),
    ("reversed-equality", ACCEPT.replace("size==(2*count)+extra", "(2*count)+extra==size")
        + COMPUTE + call("compute(1,2)"), 42),
    ("forwarded-equation", ACCEPT + RELAY + call("relay(4,1,2)"), 42),
    ("multiple-equations", ACCEPT + RELAY.replace("requires size", "requires extra==2, size")
        + call("relay(4,1,2)"), 42),
    ("supplier-equation", ("use part1.omg;" + COMPUTE.replace("accept(", "|part1|::accept(")
        + call("compute(1,2)"), ACCEPT), 42),
    ("block-bound", BLOCK, 42),
    ("block-too-short", BLOCK.replace("read(@entries[..],0,1,2)", "read(@entries[..],0,1,3)"), 7),
)

REFUSALS = (
    ("wrong-constant", ACCEPT + call("accept(5,1,2)"), 2),
    ("wrong-factor", ACCEPT + COMPUTE.replace("2*count", "3*count") + call("compute(1,2)"), 2),
    ("reordered-operands", ACCEPT + COMPUTE.replace("accept(size,count,extra)", "accept(size,extra,count)")
        + call("compute(1,2)"), 2),
    ("different-premise", ACCEPT + RELAY.replace("2*count", "3*count") + call("relay(5,1,2)"), 2),
    ("stale-premise", ACCEPT + RELAY.replace("count:u32", "mutable count:u32")
        .replace("{accept", "{count=3;accept") + call("relay(4,1,2)"), 2),
    ("stale-snapshot", ACCEPT + COMPUTE.replace("count:u32", "mutable count:u32")
        .replace("let size:u32=(2*count)", "let old:u32=count;let size:u32=(2*old)")
        .replace("accept(size", "count=3;accept(size") + call("compute(1,2)"), 2),
    ("u32-overflow", ACCEPT + call("accept(0,2147483648u32,0)"), 2),
    ("oversize-operand", ACCEPT + call("accept(0,4294967295u32,2)"), 2),
    ("different-carrier", ACCEPT.replace("2*count", "2u8*count") + call("accept(4,1,2)"), 2),
    ("wrapping-operator", ACCEPT.replace("2*count", "2 *% count") + call("accept(4,1,2)"), 2),
    ("unrelated-operand", BLOCK.replace("inside(view,pos,count,extra,size)", "inside(view,pos,count,count,size)"), 2),
    # Left association avoids spending the parser's grouping budget.
    ("equality-term-depth", ACCEPT.replace("(2*count)", "2*count" + "+0"*130) + call("accept(4,1,2)"), 2),
)


if __name__ == "__main__":
    run_cases(__doc__, PROGRAMS, REFUSALS)
