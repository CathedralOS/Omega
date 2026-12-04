"""Check the backing, element width and borrowing authority of exclusive slice arguments."""
from compiler_cases import run_cases


TYPES = "public data Row [copy] { first:u64; value:u8; }"
EDIT = """use part2.omg;
public machine set(rows:@mutable [|part2|::Row], i:u64, row:|part2|::Row)
requires i < rows.length { rows[i] = row; }
public machine call_set(rows:@mutable [|part2|::Row], row:|part2|::Row)
requires rows.length>0 { set(rows, 0, row); }
"""
MAIN = """use part1.omg; use part2.omg;
machine main()->u8 {
    let mutable rows:[|part2|::Row;3];
    rows[0]=|part2|::Row{first:12,value:7};
    rows[2]=|part2|::Row{first:19,value:8};
    |part1|::call_set(@mutable rows[1..2], |part2|::Row{first:101,value:42});
    match rows[0].first==12 && rows[2].value==8 && rows[1].first==101 {true->rows[1].value,_->0}
}"""
READ = """machine head(view:@[u16])->u16 requires view.length>0 {view[0]}
machine inspect(view:@mutable [u16])->u16 requires view.length>0 {head(view)}
machine main()->u8 {let mutable array:[u16;2]; array[1]=513;
    match inspect(@mutable array[1..])==513u16 {true->42,_->7}}"""
BYTE = """machine put(view:@mutable [u8]) requires view.length>1 {view[1]=42;}
machine main()->u8 {let mutable array:[u8;3]; array[2]=99; put(@mutable array[..]);
    match array[2]==99 {true->array[1],_->7}}"""
ALIASES = """machine consume(x:@mutable [u8], y:@[u8])->u8 {42}
machine relay(x:@mutable [u8])->u8 {consume(x,x)}
machine main()->u8 {let mutable a:[u8;2];relay(@mutable a[..])}"""
DIRECT = """machine consume(x:@mutable [u8], y:u8)->u8 {42}
machine relay(x:@mutable [u8])->u8 requires x.length>0 {consume(x,x[0])}
machine main()->u8 {let mutable a:[u8;2];relay(@mutable a[..])}"""
SET = """machine put(view:@mutable [u8],i:u64,value:u8) requires i<view.length {view[i]=value;}"""
REBORROW = SET + """
machine relay(view:@mutable [u8]) requires view.length>=3 {
    put(@mutable view[1..3],0,42);
}
machine main()->u8 {let mutable a:[u8;4]; a[0]=4;a[3]=9;
    relay(@mutable a[..]);
    match a[0]==4 && a[3]==9 {true->a[1],_->7}
}"""
DISJOINT = """machine edit(a:@mutable [u8],b:@mutable [u8]) requires a.length>0,b.length>0 {a[0]=12;b[0]=42;}
machine main()->u8 {let mutable a:[u8;2];let mutable b:[u8;2];
    edit(@mutable a[..],@mutable b[..]);match a[0]==12 {true->b[0],_->7}}"""
WRONG_BOUND = """machine edit(left:@mutable [u8],right:@[u8],i:u64) requires i<right.length {left[i]=42;}
machine main()->u8 {42}"""
FROZEN = """machine read(view:@[u8]) {put(@mutable view[..],0,42);}
machine main()->u8 {42}""" + SET
LATER_EFFECT = """machine overwrite(view:@mutable [u8])->u8 requires view.length>0 {view[0]=99;42}
machine edit(view:@mutable [u8]) requires view.length>0 {view[0]=overwrite(view);}
machine main()->u8 {let mutable a:[u8;2];edit(@mutable a[..]);a[0]}"""
IMPLICIT = """machine edit(view:@mutable [u8]){}
machine main()->u8{let mutable a:[u8;2];edit(a[..]);42}"""
LOCAL = """machine main()->u8{let mutable a:[u8;2];let view:@mutable [u8]=@mutable a[..];42}"""

PROGRAMS = [
    ("exclusive-reborrow", REBORROW, 42),
    ("independent-backing", DISJOINT, 42),
    ("record-subrange", (MAIN, EDIT, TYPES), 42),
    ("exclusive-to-shared", READ, 42),
    ("packed-byte-neighbor", BYTE, 42),
]
REFUSALS = [
    ("another-slice-bound", WRONG_BOUND, 2),
    ("shared-to-exclusive", FROZEN, 2),
    ("two-exclusive-arguments", ALIASES.replace("y:@[u8]", "y:@mutable [u8]"), 1),
    ("overwriting-borrowed-backing", LATER_EFFECT, 2),
    ("implicit-exclusive", IMPLICIT, 2),
    ("local-exclusive", LOCAL, 2),
    ("empty-exclusive-reborrow", REBORROW.replace("view[1..3]", "view[1..1]"), 2),
    ("wrong-borrow", BYTE.replace("@mutable array[..]","@array[..]"),2),
    ("undefined-bound", BYTE.replace(" requires view.length>1",""),2),
    ("shared-write", BYTE.replace("view:@mutable","view:@").replace("@mutable array[..]","@array[..]"),1),
    ("no-mutable-backing", READ.replace("let mutable array:[u16;2]; array[1]=513;","let array:[u16;2]=[7,513];"),1),
    ("overlap-forward", ALIASES,1),
    ("read-while-lent", DIRECT,1),
    ("escaped-exclusive", "machine bad()->@mutable [u8] {let mutable a:[u8;2];@mutable a[..]} machine main()->u8 {42}",2),
    ("wrong-element", READ.replace("head(view)","head(@view[..])").replace("head(view:@[u16])","head(view:@[u8])"),1),
]


if __name__ == "__main__":
    run_cases(__doc__, PROGRAMS, REFUSALS)
