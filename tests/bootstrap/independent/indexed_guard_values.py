"""Recognize repeated checked array reads on a pure edge and distinguish their locations."""
from compiler_cases import run_cases


def lookup(guard, use, inputs="1,0"):
    return f"""data Table {{map:[u32;4];other:[u32;4];values:[u8;3];}}
        machine found(table:@Table,i:u32,j:u32)->bool requires i<4,j<4 {{
            {guard} && table.values[{use}]==42
        }}
        machine main()->u8 {{
            let mutable table:Table;
            table.map[1]=2;table.values[2]=42;
            match found(@table,{inputs}) {{true->42,_->7}}
        }}"""


def increment(addend, decl):
    return f"""data Table {{items:[u8;3];}}
        machine f(table:@Table,i:u32)->bool {{
            {decl}
            i<2 && table.items[i+{addend}]==42
        }}
        machine main()->u8 {{
            let mutable table:Table;
            table.items[2]=42;
            match f(@table,1) {{true->42,_->7}}
        }}"""


PROGRAMS = [
    ("byte-update", """machine set(bytes:@mutable [u8;4],index:u32,mask:u8) requires index<4 {
        bytes[index] = bytes[index] | mask;
    } machine main()->u8 {
        let mutable bytes:[u8;4]; bytes[1]=40; set(@mutable bytes,1,2); bytes[1]
    }""", 42),
    ("copy-before-indexed-write", """machine main()->u8 {
        let mutable bytes:[u8;2]; bytes[1]=42; bytes[0]=bytes[1]; bytes[0]
    }""", 42),
    ("same-index-read", lookup("table.map[i]<3", "table.map[i]"), 42),
    ("same-literal-index", lookup("table.map[1]<3", "table.map[1]"), 42),
    ("named-high-word", """machine plus(x:u64)->u64 requires x<4 {
        let high:u64=4294967297u64;
        x+high
    } machine main()->u8 {match plus(2)==4294967299u64 {true->42,_->7}}""", 42),
    ("immutable-addend", increment("one", "let first:u32=1;let one:u32=first;"), 42),
]
REFUSALS = [
    ("mutable-backing-during-store", """machine change(bytes:@mutable [u8;2])->u8 { bytes[0]=7;42 }
        machine main()->u8 { let mutable bytes:[u8;2];bytes[0]=change(@mutable bytes);bytes[0] }""", 2),
    ("intervening-write", """data Table {map:[u32;4];values:[u8;3];}
        machine change(table:@mutable Table)->u8 {table.map[0]=3;0}
        machine f(table:@mutable Table)->bool {
            table.map[0]<3 && change(table)==table.values[table.map[0]]
        }machine main()->u8{42}""", 2),
    ("different-index", lookup("table.map[j]<3", "table.map[i]"), 2),
    ("different-literal-index", lookup("table.map[0]<3", "table.map[1]"), 2),
    ("different-field", lookup("table.other[i]<3", "table.map[i]"), 2),
    ("too-large-endpoint", lookup("table.map[i]<=3", "table.map[i]"), 2),
    ("mutated-addend", increment("delta", "let mutable delta:u32=1;delta=2;"), 2),
    ("same-low-wide-addend", """data Table {items:[u8;3];}
        machine f(table:@Table,i:u64)->bool {
            let high:u64=4294967297u64;
            i<2 && table.items[i+high]==42
        }machine main()->u8{42}""", 2),
    ("other-backing", """data Table {map:[u32;4];values:[u8;3];}
        machine f(a:@Table,b:@Table,i:u32)->bool requires i<4 {
            a.map[i]<3 && a.values[b.map[i]]==42
        }machine main()->u8{42}""", 2),
]


if __name__ == "__main__":
    run_cases(__doc__, PROGRAMS, REFUSALS)
