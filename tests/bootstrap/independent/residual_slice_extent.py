"""Check remaining slice capacity at the call and use it for a strict access."""
from compiler_cases import run_cases


READ = """
machine read(bytes:@[u8],start:u64,count:u64,index:u64)->u8
requires start<=bytes.length, count<=bytes.length-start, index<count {
    bytes[start+index]
}
"""
ROUTE = """
machine route(bytes:@[u8],other:@[u8],start:u64,count:u64,index:u64)->u8 {
    transition start<=bytes.length && count<=bytes.length-start && index<count {
        true -> read(bytes,start,count,index),
        _ -> 7
    }
}
"""
MAIN = 'machine main()->u8 {route("ab*","",1,2,1)}'
ACCEPT = 'machine accept(bytes:@[u8],start:u64,count:u64)->u8 requires count<=bytes.length-start {42}'
FORWARD = """
machine forward(bytes:@[u8],start:u64,count:u64)->u8
requires start+count<=bytes.length {accept(bytes,start,count)}
"""
EMPTY = 'machine main()->u8 {forward("",0,0)}'
DIRECT = 'machine main()->u8 {accept("abc",1,2)}'

PROGRAMS = (
    ('last-byte', READ+ROUTE+MAIN, 42),
    ('other-addend-order', READ.replace('bytes[start+index]', 'bytes[index+start]')+ROUTE+MAIN, 42),
    ('empty', ACCEPT+FORWARD+EMPTY, 42),
    ('past-guard', READ+ROUTE+MAIN.replace('1,2,1','2,2,1'), 7),
    ('underflow-guard', READ+ROUTE+MAIN.replace('1,2,1','4,2,1'), 7),
    ('cross-file', ('use part1.omg;'+ROUTE.replace('-> read(', '-> |part1|::read(')+MAIN, 'public '+READ), 42),
)
REFUSALS = (
    ('past-end', ACCEPT+DIRECT.replace('1,2','1,3'), 2),
    ('wide-offset', ACCEPT+DIRECT.replace('1,2','4294967296,0'), 2),
    ('strict-at-end', ACCEPT.replace('count<=', 'count<')+DIRECT, 2),
    ('inclusive-index', READ.replace('index<count','index<=count')+ROUTE+MAIN, 2),
    ('different-slice', READ+ROUTE.replace('-> read(bytes','-> read(other')+MAIN, 2),
    ('different-addends', READ+ROUTE.replace('read(bytes,start,count,index)','read(bytes,count,count,index)')+MAIN, 2),
    ('different-index', READ.replace('bytes[start+index]', 'bytes[start+count]')+ROUTE+MAIN, 2),
    ('conditional-guard', READ+ROUTE.replace('&& index<count','|| index<count')+MAIN, 2),
    ('wrapping-subtraction', ACCEPT.replace('length-start','length-%start')+DIRECT, 2),
)
if __name__ == "__main__":
    run_cases(__doc__, PROGRAMS, REFUSALS)
