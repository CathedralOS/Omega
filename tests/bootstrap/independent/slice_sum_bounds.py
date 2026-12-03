"""Check exact addition widened to a bound on a particular slice."""
from compiler_cases import run_cases

SINK = "machine accept(i:u32,n:u32,view:@[u8])->u8 requires ((i+n) as u64) <= view.length {42}"
MAIN = "machine main()->u8 {let buf:[u8;4]=[7,0,0,42];accept(1,3,@buf[..])}"
ROUTE = """
machine route(i:u32,n:u32,view:@[u8],other:@[u8])->u8 requires i<=8, n<=8 {
    transition ((i+n) as u64) <= view.length {
        true -> inside(i,n,view), _ -> 7
    }
    machine inside(i:u32,n:u32,v:@[u8])->u8 requires ((n+i) as u64) <= v.length {
        accept(i,n,v)
    }
}
"""
START = "machine main()->u8 {let buf:[u8;4]=[7,0,0,42]; route(1,3,@buf[..],@buf[0..1])}"
PROGRAMS = (
    ('sum-at-boundary', SINK+MAIN, 42),
    ('sum-in-empty', SINK+MAIN.replace('1,3,@buf[..]', '0,0,@buf[1..1]'), 42),
    ('sum-strict', SINK.replace('<=','<')+MAIN.replace('1,3','1,2'), 42),
    ('sum-forward', SINK+ROUTE+START, 42),
    ('sum-false-path', SINK+ROUTE+START.replace('route(1,3','route(2,3'), 7),
    ('sum-cross-file', ('use part1.omg;'+MAIN.replace('accept(', '|part1|::accept('), 'public '+SINK),42),
)
REFUSALS = (
    ('sum-past-end',SINK+MAIN.replace('1,3','1,4'),2),
    ('sum-strict-at-end',SINK.replace('<=','<')+MAIN,2),
    ('sum-wide-overflow',SINK+MAIN.replace('1,3','4294967295,1'),2),
    ('sum-wrong-slice',SINK+ROUTE.replace('inside(i,n,view)','inside(i,n,other)')+START,2),
    ('sum-wrong-addend',SINK+ROUTE.replace('inside(i,n,view)','inside(n,n,view)')+START,2),
    ('sum-unproved',SINK+ROUTE.replace('((i+n) as u64) <= view.length {\n        true','true {\n        true')+START,2),
    ('sum-wrap-domain',SINK.replace('(i+n)', '(i +% n)')+MAIN,2),
)
if __name__ == "__main__":
    run_cases(__doc__, PROGRAMS, REFUSALS)
