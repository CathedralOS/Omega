"""Use exact slice lengths for checked calls and indexed reads."""
from compiler_cases import run_cases

SINK = """
machine pick(data:@[u8],size:u64,index:u64)->u8
requires size==data.length,index<size { data[index] }
"""
RELAY = """
machine relay(a:@[u8],b:@[u8],n:u64,i:u64)->u8 {
    transition n==a.length && i<n {
        true -> pick(a,n,i), _ -> 7
    }
}
"""
MAIN = 'machine main()->u8 {relay("12*","",3,2)}'
FORWARD = """
machine pass(s:@[u8],length:u64,i:u64)->u8
requires s.length==length, i<length {pick(s,length,i)}
"""
DIRECT = 'machine main()->u8 {pick("12*",3,2)}'
ACCEPT = 'machine accept(s:@[u8],n:u64)->u8 requires n==s.length {42}'
PROGRAMS = (
    ('literal', SINK + DIRECT, 42),
    ('guard', SINK + RELAY + MAIN, 42),
    ('false-arm', SINK + RELAY + MAIN.replace('3,2', '2,1'), 7),
    ('forwarded', SINK + FORWARD + DIRECT.replace('pick(', 'pass('), 42),
    ('equal-empty', ACCEPT + 'machine main()->u8 {accept("",0)}', 42),
    ('own-length', ACCEPT + 'machine relay(s:@[u8])->u8 {accept(s,s.length)} machine main()->u8 {relay("hi")}', 42),
    ('two-bounds', SINK + RELAY.replace('n==a.length', 'n<=a.length && a.length<=n') + MAIN, 42),
    ('cross-file', ('use part1.omg;' + RELAY.replace('pick(', '|part1|::pick(') + MAIN, 'public ' + SINK), 42),
)
REFUSALS = (
    ('too-small', SINK + DIRECT.replace('3,2', '2,1'), 2),
    ('too-large', SINK + DIRECT.replace('3,2', '4,2'), 2),
    ('wrong-descriptor', SINK + RELAY.replace('pick(a,', 'pick(b,') + MAIN, 2),
    ('wrong-count', SINK + RELAY.replace('pick(a,n,i)', 'pick(a,i,i)') + MAIN, 2),
    ('strict-end', SINK.replace('index<size', 'index<=size') + DIRECT, 2),
    ('only-upper', SINK + RELAY.replace('n==a.length', 'n<=a.length') + MAIN, 2),
    ('only-lower', SINK + RELAY.replace('n==a.length', 'a.length<=n') + MAIN, 2),
    ('wrong-branch', SINK + RELAY.replace('n==a.length', 'n!=a.length') + MAIN, 2),
    ('disjunction', SINK + RELAY.replace('n==a.length', '(n<=a.length || a.length<=n)') + MAIN, 2),
    ('wide-literal', ACCEPT + 'machine main()->u8 {accept("",4294967296)}', 2),
)

if __name__ == "__main__":
    run_cases(__doc__, PROGRAMS, REFUSALS)
