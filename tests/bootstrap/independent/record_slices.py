"""Check nominal shared slices across a later declaration and copy their complete records."""
from compiler_cases import run_cases

types = "public data Row [copy] { first:u64; second:u64; tag:u8; }"
consumer = """use part2.omg;
public machine read(rows:@[|part2|::Row],index:u64)->|part2|::Row
    requires index < rows.length {rows[index]}
public machine middle(rows:@[|part2|::Row],low:u64,high:u64)->u8
    requires low<=high,high<=rows.length {head(@rows[low..high])}
machine head(rows:@[|part2|::Row])->u8 {
    transition rows.length>0 {true->take(rows),_->7}
    machine take(rows:@[|part2|::Row])->u8 requires rows.length>0 {
        let row:|part2|::Row=read(rows,0);
        match row.first==101 && row.second==202 {true->row.tag,_->8}
    }
}"""
main = """use part1.omg; use part2.omg;
machine main()->u8 {
    let mutable rows:[|part2|::Row;3];
    rows[1]=|part2|::Row{first:101,second:202,tag:42};
    let saved:|part2|::Row=|part1|::read(@rows[1..3],0);
    let by_range:u8=|part1|::middle(@rows[..],1,2);
    rows[1]=|part2|::Row{first:0,second:0,tag:9};
    match saved.first==101 && saved.second==202 && saved.tag==42 && by_range==42 && rows[1].tag==9 {true->42,_->7}
}"""
direct = """use part2.omg;
public machine last(rows:@[|part2|::Row],index:u64)->u8
    requires index<rows.length {rows[index].tag}"""
direct_main = """use part1.omg; use part2.omg;
machine main()->u8 {
    let mutable rows:[|part2|::Row;3];
    rows[1]=|part2|::Row{first:101,second:202,tag:42};
    |part1|::last(@rows[..],1)
}"""
move = """use part2.omg;
public machine take(rows:@[|part2|::Row],index:u64)->u8 requires index<rows.length {
    let moved:|part2|::Row=rows[index]; moved.tag
}"""
empty_view = """data Empty requires false {}
machine size(items:@[Empty])->u64 {items.length}
machine forward(items:@[Empty])->u64 {size(@items[..])}
machine main()->u8 {42}"""

PROGRAMS = [
    ("nominal-record-subranges", (main, consumer, types), 42),
    ("empty-backing-reborrow", empty_view, 42),
    ("nominal-record-projection", (direct_main, direct, types), 42),
]

REFUSALS = [
    ("record-slice-missing-bound", (main, consumer.replace("requires index < rows.length", ""), types), 2),
    ("record-slice-affine-read", ("machine main()->u8{42}", move, types.replace(" [copy]", "")), 2),
    ("record-slice-distinct-nominal",
     (main, consumer.replace("|part2|::Row", "|part2|::Other"), types + types.replace("Row", "Other")), 1),
]


if __name__ == "__main__":
    run_cases(__doc__, PROGRAMS, REFUSALS)
